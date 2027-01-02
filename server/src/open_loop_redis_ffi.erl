%% Short-lived RESP2 command connections never replay uncertain outcomes.
%% The dedicated Pub/Sub connection restores its subscriptions.
-module(open_loop_redis_ffi).
-behaviour(gen_server).

-export([parse_url/1, named/0, start/2, cast_command/2, subscribe/3, unsubscribe/1, put_once_capped/5, read_value/1, replace_value/5, delete_value/3]).
-export([init/1, handle_call/3, handle_cast/2, handle_info/2, terminate/2, format_status/1]).

-define(COMMAND, open_loop_redis_command).
-define(SUBSCRIBER, open_loop_redis_subscriber).
-define(TIMEOUT, 1800).
-define(HEARTBEAT, 5000).

parse_url(Url) ->
    try
        #{scheme := Scheme, host := Host} = Uri = uri_string:parse(Url),
        true = Scheme =:= <<"redis">> orelse Scheme =:= <<"rediss">>,
        true = byte_size(Host) > 0,
        false = maps:is_key(query, Uri) orelse maps:is_key(fragment, Uri),
        Port = maps:get(port, Uri, 6379),
        true = is_integer(Port) andalso Port >= 1 andalso Port =< 65535,
        Path = maps:get(path, Uri, <<>>),
        Db = case Path of
            <<>> -> 0;
            <<"/">> -> 0;
            <<"/", Digits/binary>> ->
                true = re:run(Digits, <<"^[0-9]{1,10}$">>, [dollar_endonly, {capture, none}]) =:= match,
                binary_to_integer(Digits)
        end,
        true = Db =< 2147483647,
        Auth = case maps:find(userinfo, Uri) of
            error -> [];
            {ok, UserInfo} ->
                case binary:split(UserInfo, <<":">>) of
                    [<<>>, Pass] -> [<<"AUTH">>, unquote(Pass)];
                    [User, Pass] -> [<<"AUTH">>, unquote(User), unquote(Pass)];
                    [Pass] -> [<<"AUTH">>, unquote(Pass)]
                end
        end,
        true = lists:all(fun(X) -> byte_size(X) > 0 end, Auth),
        {ok, #{tls => Scheme =:= <<"rediss">>, host => binary_to_list(Host),
               port => Port, db => Db, auth => Auth}}
    catch
        _:_ -> {error, <<"invalid DROPPASS_REDIS_URL">>}
    end.

unquote(Data) ->
    Value = uri_string:percent_decode(Data),
    true = is_binary(Value),
    Value.

named() -> {?COMMAND, ?SUBSCRIBER}.

start(Config, Named) ->
    Options = [{timeout, 2 * ?TIMEOUT + 500}],
    Start = case Named of
        true -> gen_server:start_link({local, ?COMMAND}, ?MODULE, {command, Config, true}, Options);
        false -> gen_server:start_link(?MODULE, {command, Config, false}, Options)
    end,
    case Start of
        {ok, Pid} ->
            Sub = gen_server:call(Pid, subscriber),
            {ok, {started, Pid, {Pid, Sub}}};
        _ -> {error, <<"Redis startup connection or authentication failed">>}
    end.

%% Approval state lives only until the original request expires.
put_once_capped({Scope, Id}, Key, Value, TtlSeconds, Limit) ->
    %% Match Redis expiry precision. Rounding TIME down to seconds could
    %% release a slot while the corresponding request is still live.
    Script = <<"if redis.call('EXISTS',KEYS[1]) == 1 then return 'duplicate' end "
               "local t = redis.call('TIME') "
               "local now = t[1]*1000 + math.floor(t[2]/1000) "
               "local ttl = tonumber(ARGV[3])*1000 "
               "redis.call('ZREMRANGEBYSCORE',KEYS[2],'-inf',now) "
               "if redis.call('ZCARD',KEYS[2]) >= tonumber(ARGV[4]) then return 'rate_limited' end "
               "redis.call('SET',KEYS[1],ARGV[2],'PX',ttl,'NX') "
               "redis.call('ZADD',KEYS[2],now+ttl,ARGV[1]) "
               "if redis.call('PTTL',KEYS[2]) < ttl then redis.call('PEXPIRE',KEYS[2],ttl) end "
               "return 'created'">>,
    case command([<<"EVAL">>, Script, <<"2">>, Key, Scope, Id, Value,
                  integer_to_binary(TtlSeconds), integer_to_binary(Limit)]) of
        {ok, {text, <<"created">>}} -> {ok, created};
        {ok, {text, <<"duplicate">>}} -> {ok, duplicate};
        {ok, {text, <<"rate_limited">>}} -> {ok, rate_limited};
        {ok, _} -> rejected();
        Error -> Error
    end.

read_value(Key) ->
    case command([<<"GET">>, Key]) of
        {ok, {text, Value}} -> {ok, {some, Value}};
        {ok, null} -> {ok, none};
        Error -> Error
    end.

replace_value(Key, Previous, Next, Channel, {Scope, Id}) ->
    Script = <<"if redis.call('GET',KEYS[1]) ~= ARGV[1] then return 0 end "
               "redis.call('SET',KEYS[1],ARGV[2],'KEEPTTL') "
               "if KEYS[2] then redis.call('ZREM',KEYS[2],ARGV[4]) end "
               "if ARGV[3] ~= '' then redis.call('PUBLISH',ARGV[3],'ready') end return 1">>,
    Args = case {Scope, Id} of
        {<<>>, <<>>} -> [<<"1">>, Key, Previous, Next, Channel];
        _ -> [<<"2">>, Key, Scope, Previous, Next, Channel, Id]
    end,
    case command([<<"EVAL">>, Script | Args]) of
        {ok, {number, 1}} -> {ok, true};
        {ok, {number, 0}} -> {ok, false};
        Error -> Error
    end.

delete_value(Key, Previous, {Scope, Id}) ->
    Script = <<"if redis.call('GET',KEYS[1]) ~= ARGV[1] then return 0 end "
               "redis.call('DEL',KEYS[1]) "
               "if KEYS[2] then redis.call('ZREM',KEYS[2],ARGV[2]) end return 1">>,
    Args = case {Scope, Id} of
        {<<>>, <<>>} -> [<<"1">>, Key, Previous];
        _ -> [<<"2">>, Key, Scope, Previous, Id]
    end,
    case command([<<"EVAL">>, Script | Args]) of
        {ok, {number, 1}} -> {ok, true};
        {ok, {number, 0}} -> {ok, false};
        Error -> Error
    end.

command(Parts) ->
    safe_call(?COMMAND, {command, Parts, deadline()}, ?TIMEOUT + 100).

cast_command({Cmd, _}, Parts) ->
    gen_server:cast(Cmd, {command, Parts, deadline()}),
    nil.

subscribe({_, Sub}, Channel, Handler) ->
    safe_call(Sub, {subscribe, Channel, self(), Handler}, ?TIMEOUT + 100).

unsubscribe(Channel) ->
    gen_server:cast(?SUBSCRIBER, {unsubscribe, Channel, self()}),
    nil.

safe_call(undefined, _, _) -> unavailable();
safe_call(Server, Message, Timeout) ->
    try gen_server:call(Server, Message, Timeout)
    catch exit:_ -> unavailable()
    end.

unavailable() -> {error, <<"Redis broker unavailable">>}.
rejected() -> {error, <<"Redis rejected command">>}.

init({command, Config, Named}) ->
    mark_sensitive(),
    case connect(Config, deadline()) of
        {ok, Socket} ->
            close(Socket),
            Start = case Named of
                true -> gen_server:start_link({local, ?SUBSCRIBER}, ?MODULE, {subscriber, Config}, []);
                false -> gen_server:start_link(?MODULE, {subscriber, Config}, [])
            end,
            case Start of
                {ok, Sub} ->
                    {ok, #{config => Config, socket => none, sub => Sub, retry => none}};
                _ -> ignore
            end;
        error -> ignore
    end;
init({subscriber, Config}) ->
    mark_sensitive(),
    case connect(Config, deadline()) of
        {ok, Socket} ->
            case activate(Socket) of
                ok ->
                    tick(),
                    {ok, #{config => Config, socket => Socket, buffer => <<>>, channels => #{},
                           acknowledgements => #{}, pong_pending => false, backoff => 100}};
                _ ->
                    close(Socket),
                    ignore
            end;
        error -> ignore
    end.

handle_call(subscriber, _, #{sub := Sub} = State) ->
    {reply, Sub, State};
handle_call({command, Parts, Deadline}, From, State) ->
    dispatch(From, Parts, Deadline, State),
    {noreply, State};
handle_call({subscribe, Channel, Pid, Handler}, From, #{channels := Channels} = State) ->
    Prev = maps:get(Channel, Channels, #{}),
    Watch = case maps:find(Pid, Prev) of
        {ok, {Mon, _}} -> Mon;
        error -> monitor(process, Pid)
    end,
    Next = State#{channels := Channels#{Channel => Prev#{Pid => {Watch, Handler}}}},
    add_subscription(Channel, map_size(Prev) =:= 0, From, Next).

handle_cast({command, Parts, Deadline}, State) ->
    dispatch(none, Parts, Deadline, State),
    {noreply, State};
handle_cast({unsubscribe, Channel, Pid}, State) ->
    {noreply, remove_subscription(Channel, Pid, State)}.

handle_info(dial_failed, #{retry := _} = State) ->
    {noreply, State#{retry := now_ms() + 250}};
handle_info({tcp, Handle, Data}, #{socket := {tcp, Handle}} = State) ->
    {noreply, incoming(Data, State)};
handle_info({ssl, Handle, Data}, #{socket := {tls, Handle}} = State) ->
    {noreply, incoming(Data, State)};
handle_info({tcp_closed, Handle}, #{socket := {tcp, Handle}} = State) ->
    {noreply, disconnected(State)};
handle_info({ssl_closed, Handle}, #{socket := {tls, Handle}} = State) ->
    {noreply, disconnected(State)};
handle_info({tcp_error, Handle, _}, #{socket := {tcp, Handle}} = State) ->
    {noreply, disconnected(State)};
handle_info({ssl_error, Handle, _}, #{socket := {tls, Handle}} = State) ->
    {noreply, disconnected(State)};
handle_info(heartbeat, #{socket := Socket, pong_pending := Pending} = State) ->
    tick(),
    Next = case {Socket, Pending} of
        {none, _} -> State;
        {_, true} -> disconnected(State);
        {_, false} ->
            case send(Socket, encode([<<"PING">>])) of
                ok -> State#{pong_pending := true};
                _ -> disconnected(State)
            end
    end,
    {noreply, Next};
handle_info(reconnect, #{socket := none, config := Config, channels := Channels} = State) ->
    Next = case connect(Config, deadline()) of
        {ok, Socket} ->
            Names = maps:keys(Channels),
            case subscribe_channels(Socket, Names) of
                ok ->
                    case activate(Socket) of
                        ok -> State#{socket := Socket,
                                     acknowledgements := maps:from_keys(Names, []),
                                     backoff := 100};
                        _ -> close(Socket), schedule_reconnect(State)
                    end;
                _ -> close(Socket), schedule_reconnect(State)
            end;
        error -> schedule_reconnect(State)
    end,
    {noreply, Next};
handle_info({'DOWN', _, process, Pid, _}, #{channels := Channels} = State) ->
    Next = maps:fold(fun(Channel, _, Acc) -> remove_subscription(Channel, Pid, Acc) end,
                     State, Channels),
    {noreply, Next};
handle_info(_, State) -> {noreply, State}.

terminate(_, #{socket := Socket} = State) ->
    close(Socket),
    case maps:find(sub, State) of
        {ok, Sub} -> exit(Sub, shutdown);
        error -> ok
    end.

%% The native runtime may omit the OTP tracing flag. Status and failures
%% are scrubbed independently, including in the native executable.
mark_sensitive() ->
    try process_flag(sensitive, true) of _ -> ok
    catch error:badarg -> ok
    end.

format_status(Status) ->
    maps:map(fun(log, _) -> []; (_, _) -> redacted end, Status).

add_subscription(_, _, _, #{socket := none} = State) ->
    {reply, unavailable(), State};
add_subscription(Channel, First, From, #{socket := Socket, acknowledgements := Acks} = State) ->
    case maps:find(Channel, Acks) of
        {ok, Waiters} when not First ->
            {noreply, State#{acknowledgements := Acks#{Channel => [From | Waiters]}}};
        error when not First ->
            {reply, {ok, nil}, State};
        _ ->
            case subscribe_channels(Socket, [Channel]) of
                ok -> {noreply, State#{acknowledgements := Acks#{Channel => [From]}}};
                _ -> {reply, unavailable(), disconnected(State)}
            end
    end.

subscribe_channels(_, []) -> ok;
subscribe_channels(Socket, Channels) -> send(Socket, encode([<<"SUBSCRIBE">> | Channels])).

remove_subscription(Channel, Pid, #{channels := Channels, socket := Socket} = State) ->
    Current = maps:get(Channel, Channels, #{}),
    case maps:take(Pid, Current) of
        error -> State;
        {{Monitor, _}, Remaining} ->
            demonitor(Monitor, [flush]),
            case map_size(Remaining) of
                0 ->
                    Next = State#{channels := maps:remove(Channel, Channels)},
                    case Socket of
                        none -> Next;
                        _ ->
                            case send(Socket, encode([<<"UNSUBSCRIBE">>, Channel])) of
                                ok -> Next;
                                _ -> disconnected(Next)
                            end
                    end;
                _ -> State#{channels := Channels#{Channel => Remaining}}
            end
    end.

incoming(Data, #{buffer := Buffer, socket := Socket} = State) ->
    case consume(<<Buffer/binary, Data/binary>>, State) of
        error -> disconnected(State);
        Next ->
            case activate(Socket) of
                ok -> Next;
                _ -> disconnected(Next)
            end
    end.

consume(Buffer, State) ->
    case parse(Buffer) of
        more -> State#{buffer := Buffer};
        {ok, redis_error, _} -> error;
        {ok, Value, Rest} -> consume(Rest, dispatch(Value, State));
        error -> error
    end.

dispatch({items, [{text, <<"message">>}, {text, Channel}, {text, Payload}]},
         #{channels := Channels} = State) ->
    maps:foreach(fun(_, {_, Handler}) ->
        try Handler(Payload) catch _:_ -> ok end
    end, maps:get(Channel, Channels, #{})),
    State;
dispatch({items, [{text, <<"subscribe">>}, {text, Channel}, _]},
         #{acknowledgements := Acks} = State) ->
    lists:foreach(fun(From) -> gen_server:reply(From, {ok, nil}) end,
                  maps:get(Channel, Acks, [])),
    State#{acknowledgements := maps:remove(Channel, Acks)};
dispatch({items, [{text, <<"pong">>}, _]}, State) -> State#{pong_pending := false};
dispatch({text, <<"PONG">>}, State) -> State#{pong_pending := false};
dispatch(_, State) -> State.

disconnected(#{socket := Socket, acknowledgements := Acks, channels := Channels} = State) ->
    close(Socket),
    %% Redis Pub/Sub has no replay. Force connected vault clients to
    %% resume from the S3 cursor if this subscription had a gap.
    maps:foreach(fun(_, Subscribers) ->
        maps:foreach(fun(_, {_, Handler}) ->
            try Handler(<<"disconnect">>) catch _:_ -> ok end
        end, Subscribers)
    end, Channels),
    lists:foreach(fun(From) -> gen_server:reply(From, unavailable()) end,
                  lists:append(maps:values(Acks))),
    schedule_reconnect(State#{socket := none, buffer := <<>>,
                             acknowledgements := #{}, pong_pending := false}).

schedule_reconnect(#{backoff := Delay} = State) ->
    erlang:send_after(Delay, self(), reconnect),
    State#{backoff := min(Delay * 2, ?HEARTBEAT)}.

tick() -> erlang:send_after(?HEARTBEAT, self(), heartbeat).

%% The coordinator owns the shared dial cooldown. Each command owns its
%% socket, so a stalled exchange cannot delay unrelated calls or publications.
dispatch(From, Parts, Deadline, #{config := Config, retry := Retry}) ->
    case time_left(Deadline) > 0 andalso (Retry =:= none orelse now_ms() >= Retry) of
        false -> reply_command(From, unavailable());
        true ->
            Owner = self(),
            spawn(fun() ->
                mark_sensitive(),
                Response = case connect(Config, Deadline) of
                    {ok, Sock} ->
                        try exchange(Sock, Parts, Deadline) of
                            {ok, redis_error} -> rejected();
                            {ok, Value} -> {ok, Value};
                            error -> unavailable()
                        after close(Sock)
                        end;
                    error ->
                        Owner ! dial_failed,
                        unavailable()
                end,
                reply_command(From, Response)
            end)
    end.

reply_command(none, _) -> ok;
reply_command(From, Response) -> gen_server:reply(From, Response).

connect(Config, Deadline) ->
    try open_socket(Config, time_left(Deadline)) of
        {ok, Socket} ->
            case handshake(Socket, Config, Deadline) of
                ok -> {ok, Socket};
                error -> close(Socket), error
            end;
        _ -> error
    catch _:_ -> error
    end.

open_socket(#{tls := false, host := Host, port := Port}, Timeout) ->
    {Address, Family} = socket_address(Host),
    case gen_tcp:connect(Address, Port, Family ++ socket_options(), Timeout) of
        {ok, Socket} -> {ok, {tcp, Socket}};
        Error -> Error
    end;
open_socket(#{tls := true, host := Host, port := Port}, Timeout) ->
    {Address, Family} = socket_address(Host),
    %% OTP verifies IP literals against the IP SAN when given an address tuple.
    Sni = case is_tuple(Address) of
        true -> [];
        false -> [{server_name_indication, Host}]
    end,
    Tls = [{verify, verify_peer}, {log_level, none}, {cacerts, public_key:cacerts_get()},
           {customize_hostname_check, [{match_fun, public_key:pkix_verify_hostname_match_fun(https)}]}],
    case ssl:connect(Address, Port, Tls ++ Sni ++ Family ++ socket_options(), Timeout) of
        {ok, Socket} -> {ok, {tls, Socket}};
        Error -> Error
    end.

socket_address(Host) ->
    case inet:parse_address(Host) of
        {ok, Address} when tuple_size(Address) =:= 8 -> {Address, [inet6]};
        {ok, Address} -> {Address, []};
        _ -> {Host, []}
    end.

socket_options() -> [binary, {packet, raw}, {active, false}, {nodelay, true},
                     {send_timeout, ?TIMEOUT}, {send_timeout_close, true}].

handshake(Socket, #{auth := Auth, db := Db}, Deadline) ->
    Commands = [{Auth, <<"OK">>},
                {case Db of 0 -> []; _ -> [<<"SELECT">>, integer_to_binary(Db)] end, <<"OK">>},
                {[<<"PING">>], <<"PONG">>}],
    case lists:all(fun
        ({[], _}) -> true;
        ({Parts, Expected}) -> exchange(Socket, Parts, Deadline) =:= {ok, {text, Expected}}
    end, Commands) of
        true -> ok;
        false -> error
    end.

exchange(Socket, Parts, Deadline) ->
    try
        case send(Socket, encode(Parts)) of
            ok -> receive_reply(Socket, <<>>, Deadline, reply_shape(Parts));
            _ -> error
        end
    catch _:_ -> error
    end.

reply_shape([<<"GET">> | _]) -> value;
reply_shape(_) -> scalar.

receive_reply(Socket, Buffer, Deadline, Shape) ->
    case parse(Buffer, Shape) of
        {ok, Value, <<>>} -> {ok, Value};
        more ->
            case recv(Socket, time_left(Deadline)) of
                {ok, Data} -> receive_reply(Socket, <<Buffer/binary, Data/binary>>, Deadline, Shape);
                _ -> error
            end;
        _ -> error
    end.

send({tcp, Socket}, Data) -> gen_tcp:send(Socket, Data);
send({tls, Socket}, Data) -> ssl:send(Socket, Data).
recv({tcp, Socket}, Timeout) -> gen_tcp:recv(Socket, 0, Timeout);
recv({tls, Socket}, Timeout) -> ssl:recv(Socket, 0, Timeout).
activate({tcp, Socket}) -> inet:setopts(Socket, [{active, once}]);
activate({tls, Socket}) -> ssl:setopts(Socket, [{active, once}]).
close(none) -> ok;
close({tcp, Socket}) -> gen_tcp:close(Socket);
close({tls, Socket}) -> ssl:close(Socket).

deadline() -> now_ms() + ?TIMEOUT.
time_left(Deadline) -> max(0, Deadline - now_ms()).
now_ms() -> erlang:monotonic_time(millisecond).

%% Keep only RESP values needed by callers. Error lines never leave the parser.
encode(Parts) ->
    [<<"*">>, integer_to_binary(length(Parts)), <<"\r\n">>,
     [[<<"$">>, integer_to_binary(byte_size(Part)), <<"\r\n">>, Part, <<"\r\n">>]
      || Part <- Parts]].

parse(Binary) -> parse(Binary, true).

parse(<<>>, _) -> more;
parse(<<Type, Rest/binary>>, AllowArray) ->
    case binary:match(Rest, <<"\r\n">>) of
        {Index, 2} ->
            <<Line:Index/binary, "\r\n", Tail/binary>> = Rest,
            parse_line(Type, Line, Tail, AllowArray);
        nomatch when byte_size(Rest) =< 64 -> more;
        nomatch -> error
    end.

parse_line($+, Line, Tail, _) -> {ok, {text, Line}, Tail};
parse_line($-, _, Tail, _) -> {ok, redis_error, Tail};
parse_line($:, Line, Tail, _) ->
    case number(Line) of
        error -> error;
        Int -> {ok, {number, Int}, Tail}
    end;
parse_line($$, Line, Tail, Shape) ->
    case number(Line) of
        -1 -> {ok, null, Tail};
        N when is_integer(N), N >= 0, Shape =:= value orelse (Shape =:= event andalso N =< 4096) orelse N =< byte_size(<<"droppass:sync:">>) + 32 + 1 + 32 ->
            case Tail of
                <<Value:N/binary, "\r\n", Rest/binary>> -> {ok, {text, Value}, Rest};
                _ when byte_size(Tail) < N + 2 -> more;
                _ -> error
            end;
        _ -> error
    end;
parse_line($*, <<"2">>, Tail, true) -> parse_items(2, Tail, []);
parse_line($*, <<"3">>, Tail, true) -> parse_items(3, Tail, []);
parse_line(_, _, _, _) -> error.

number(Line) when byte_size(Line) =< 20 ->
    try binary_to_integer(Line) catch error:badarg -> error end;
number(_) -> error.

parse_items(0, Tail, Acc) -> {ok, {items, lists:reverse(Acc)}, Tail};
parse_items(N, Tail, Acc) ->
    %% The channel name bound does not apply to Profile 4 JSON events.
    Shape = case {N, Acc} of
        {1, [_, {text, <<"message">>}]} -> event;
        _ -> false
    end,
    case parse(Tail, Shape) of
        {ok, Item, Rest} -> parse_items(N - 1, Rest, [Item | Acc]);
        Other -> Other
    end.
