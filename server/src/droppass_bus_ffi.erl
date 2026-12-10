%% Single-instance coordination. Durable vault data stays in S3.
-module(droppass_bus_ffi).
-behaviour(gen_server).

-export([start/0, subscribe/2, unsubscribe/1, publish/2, put_once/3, read_value/1, replace_value/4]).
-export([init/1, handle_call/3, handle_cast/2, handle_info/2, format_status/1]).

-record(state, {members = #{}, approvals = #{}}).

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
    call({subscribe, Channel, self(), Handler}).
unsubscribe(Channel) ->
    gen_server:cast(?MODULE, {unsubscribe, Channel, self()}), nil.
publish(Channel, Payload) ->
    gen_server:cast(?MODULE, {publish, Channel, Payload}), nil.
put_once(Key, Value, TtlSeconds) -> call({put_once, Key, Value, TtlSeconds}).
read_value(Key) -> call({read_value, Key}).
replace_value(Key, Previous, Next, Channel) ->
    call({replace_value, Key, Previous, Next, Channel}).

call(Message) -> gen_server:call(?MODULE, Message, infinity).

init([]) -> {ok, #state{}}.

handle_call({subscribe, Channel, Pid, Handler}, _, State = #state{members = Members}) ->
    Ref = erlang:monitor(process, Pid),
    {reply, {ok, nil}, State#state{members = Members#{Ref => {Channel, Pid, Handler}}}};
handle_call({put_once, Key, Value, TtlSeconds}, _, State = #state{approvals = Approvals}) ->
    case live(Key, Approvals) of
        {some, _} -> {reply, {ok, false}, State};
        none ->
            Deadline = erlang:monotonic_time(millisecond) + erlang:convert_time_unit(TtlSeconds, second, millisecond),
            Timer = erlang:start_timer(Deadline, self(), Key, [{abs, true}]),
            Entry = {Value, Deadline, Timer},
            {reply, {ok, true}, State#state{approvals = Approvals#{Key => Entry}}}
    end;
handle_call({read_value, Key}, _, State = #state{approvals = Approvals}) ->
    Value = case live(Key, Approvals) of
        {some, {Body, _, _}} -> {some, Body};
        none -> none
    end,
    {reply, {ok, Value}, State};
handle_call({replace_value, Key, Previous, Next, Channel}, _, State = #state{
    approvals = Approvals, members = Members
}) ->
    case live(Key, Approvals) of
        {some, {Previous, Deadline, Timer}} ->
            case Channel of
                <<>> -> ok;
                _ -> notify(Members, Channel, <<"ready">>)
            end,
            {reply, {ok, true}, State#state{approvals = Approvals#{Key := {Next, Deadline, Timer}}}};
        _ -> {reply, {ok, false}, State}
    end.

live(Key, Approvals) ->
    Now = erlang:monotonic_time(millisecond),
    case maps:find(Key, Approvals) of
        {ok, Entry = {_, Deadline, _}} when Deadline > Now -> {some, Entry};
        _ -> none
    end.

handle_cast({publish, Channel, Payload}, State = #state{members = Members}) ->
    notify(Members, Channel, Payload),
    {noreply, State};
handle_cast({unsubscribe, Channel, Pid}, State = #state{members = Members}) ->
    Remaining = maps:filter(fun
        (Ref, {MemberChannel, MemberPid, _}) when MemberChannel =:= Channel, MemberPid =:= Pid ->
            erlang:demonitor(Ref, [flush]), false;
        (_, _) -> true
    end, Members),
    {noreply, State#state{members = Remaining}}.

notify(Members, Channel, Payload) ->
    maps:foreach(fun
        (_, {MemberChannel, _, Handler}) when MemberChannel =:= Channel -> Handler(Payload);
        (_, _) -> ok
    end, Members).

handle_info({'DOWN', Ref, process, _, _}, State = #state{members = Members}) ->
    {noreply, State#state{members = maps:remove(Ref, Members)}};
handle_info({timeout, Timer, Key}, State = #state{approvals = Approvals}) ->
    case maps:find(Key, Approvals) of
        {ok, {_, _, Timer}} -> {noreply, State#state{approvals = maps:remove(Key, Approvals)}};
        _ -> {noreply, State}
    end.

format_status(Status) ->
    maps:without([message, log], Status#{state => redacted}).
