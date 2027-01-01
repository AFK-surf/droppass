%% Single-instance coordination. Durable vault data stays in S3.
-module(droppass_bus_ffi).
-behaviour(gen_server).

-export([start/0, subscribe/2, unsubscribe/1, publish/2, put_once_capped/5, read_value/1, replace_value/5, delete_value/3]).
-export([init/1, handle_call/3, handle_cast/2, handle_info/2, format_status/1]).

-record(state, {members = #{}, approvals = #{}, pending = #{}}).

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
put_once_capped(Slot, Key, Value, TtlSeconds, Limit) ->
    call({put_once_capped, Slot, Key, Value, TtlSeconds, Limit}).
read_value(Key) -> call({read_value, Key}).
replace_value(Key, Previous, Next, Channel, Release) ->
    call({replace_value, Key, Previous, Next, Channel, Release}).
delete_value(Key, Previous, Release) ->
    call({delete_value, Key, Previous, Release}).

call(Message) -> gen_server:call(?MODULE, Message, infinity).

init([]) -> {ok, #state{}}.

handle_call({subscribe, Channel, Pid, Handler}, _, State = #state{members = Members}) ->
    Ref = erlang:monitor(process, Pid),
    {reply, {ok, nil}, State#state{members = Members#{Ref => {Channel, Pid, Handler}}}};
handle_call({put_once_capped, {Scope, Id}, Key, Value, TtlSeconds, Limit}, _,
            State = #state{approvals = Approvals, pending = Pending}) ->
    Now = erlang:monotonic_time(millisecond),
    Active = maps:filter(fun(_, Until) -> Until > Now end, maps:get(Scope, Pending, #{})),
    case live(Key, Approvals, Now) of
        {some, _} -> {reply, {ok, duplicate}, State};
        none when map_size(Active) >= Limit -> {reply, {ok, rate_limited}, State};
        none ->
            Deadline = Now + erlang:convert_time_unit(TtlSeconds, second, millisecond),
            Timer = erlang:start_timer(Deadline, self(), {Key, Scope, Id}, [{abs, true}]),
            Entry = {Value, Deadline, Timer},
            {reply, {ok, created}, State#state{
                approvals = Approvals#{Key => Entry},
                pending = Pending#{Scope => Active#{Id => Deadline}}
            }}
    end;
handle_call({read_value, Key}, _, State = #state{approvals = Approvals}) ->
    Value = case live(Key, Approvals, erlang:monotonic_time(millisecond)) of
        {some, {Body, _, _}} -> {some, Body};
        none -> none
    end,
    {reply, {ok, Value}, State};
handle_call({delete_value, Key, Previous, Release}, _, State = #state{
    approvals = Approvals
}) ->
    case live(Key, Approvals, erlang:monotonic_time(millisecond)) of
        {some, {Previous, _, Timer}} ->
            erlang:cancel_timer(Timer),
            {reply, {ok, true}, release(Release, State#state{approvals = maps:remove(Key, Approvals)})};
        _ -> {reply, {ok, false}, State}
    end;
handle_call({replace_value, Key, Previous, Next, Channel, Release}, _, State = #state{
    approvals = Approvals, members = Members
}) ->
    case live(Key, Approvals, erlang:monotonic_time(millisecond)) of
        {some, {Previous, Deadline, Timer}} ->
            case Channel of
                <<>> -> ok;
                _ -> notify(Members, Channel, <<"ready">>)
            end,
            {reply, {ok, true}, release(Release, State#state{approvals = Approvals#{Key := {Next, Deadline, Timer}}})};
        _ -> {reply, {ok, false}, State}
    end.

release({<<>>, <<>>}, State) -> State;
release({Scope, Id}, State = #state{pending = Pending}) ->
    Remaining = maps:remove(Id, maps:get(Scope, Pending, #{})),
    case map_size(Remaining) of
        0 -> State#state{pending = maps:remove(Scope, Pending)};
        _ -> State#state{pending = Pending#{Scope := Remaining}}
    end.

live(Key, Approvals, Now) ->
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
handle_info({timeout, Timer, {Key, Scope, Id}}, State = #state{approvals = Approvals}) ->
    case maps:find(Key, Approvals) of
        {ok, {_, _, Timer}} -> {noreply, release({Scope, Id}, State#state{approvals = maps:remove(Key, Approvals)})};
        _ -> {noreply, State}
    end.

format_status(Status) ->
    maps:without([message, log], Status#{state => redacted}).
