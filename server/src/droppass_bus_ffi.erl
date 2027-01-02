%% Single-instance coordination. Durable vault data stays in S3.
-module(droppass_bus_ffi).
-behaviour(gen_server).

-export([start/0, subscribe/2, unsubscribe/1, publish/2, register_redis/1, redis_client/0]).
-export([init/1, handle_call/3, handle_cast/2, handle_info/2, format_status/1]).

%% redis_resp returns a linked command/subscriber pair but has no
%% supervised constructor. Keep the OTP adapter here so the RestForOne
%% supervisor tracks the command process and restarts use the current pair.
register_redis({Command, Subscriber} = Client) ->
    try
        true = register(droppass_redis_command, Command),
        true = register(droppass_redis_subscriber, Subscriber),
        {ok, {started, Command, Client}}
    catch
        error:badarg ->
            redis_resp:stop(Client),
            {error, already_started}
    end.

redis_client() ->
    {whereis(droppass_redis_command), whereis(droppass_redis_subscriber)}.

start() ->
    case gen_server:start({local, ?MODULE}, ?MODULE, [], []) of
        {ok, Pid} ->
            spawn(fun() ->
                Ref = erlang:monitor(process, Pid),
                receive {'DOWN', Ref, process, Pid, _} -> erlang:halt(1) end
            end),
            {ok, nil};
        {error, _} -> {error, <<"could not start local coordination">>}
    end.

subscribe(Channel, Handler) ->
    gen_server:call(?MODULE, {subscribe, Channel, self(), Handler}, infinity).
unsubscribe(Channel) ->
    gen_server:cast(?MODULE, {unsubscribe, Channel, self()}), nil.
publish(Channel, Payload) ->
    gen_server:cast(?MODULE, {publish, Channel, Payload}), nil.

init([]) -> {ok, #{}}.

handle_call({subscribe, Channel, Pid, Handler}, _, Members) ->
    Ref = erlang:monitor(process, Pid),
    {reply, {ok, nil}, Members#{Ref => {Channel, Pid, Handler}}}.

handle_cast({publish, Channel, Payload}, Members) ->
    notify(Members, Channel, Payload),
    {noreply, Members};
handle_cast({unsubscribe, Channel, Pid}, Members) ->
    Remaining = maps:filter(fun
        (Ref, {MemberChannel, MemberPid, _}) when MemberChannel =:= Channel, MemberPid =:= Pid ->
            erlang:demonitor(Ref, [flush]), false;
        (_, _) -> true
    end, Members),
    {noreply, Remaining}.

notify(Members, Channel, Payload) ->
    maps:foreach(fun
        (_, {MemberChannel, _, Handler}) when MemberChannel =:= Channel -> Handler(Payload);
        (_, _) -> ok
    end, Members).

handle_info({'DOWN', Ref, process, _, _}, Members) ->
    {noreply, maps:remove(Ref, Members)}.

format_status(Status) ->
    maps:without([message, log], Status#{state => redacted}).
