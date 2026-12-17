%% Coalesce wakeups for a vault while a checkpoint is in progress. All
%% authoritative state stays in the S3 head, and other service instances
%% can compete through its CAS.
-module(droppass_compaction_ffi).
-behaviour(gen_server).

-export([start/0, submit/2, schedule/3]).
-export([init/1, handle_call/3, handle_cast/2, handle_info/2, terminate/2]).

start() ->
    case gen_server:start_link({local, ?MODULE}, ?MODULE, [], []) of
        {ok, Pid} -> {ok, {started, Pid, nil}};
        {error, Reason} ->
            {error, {init_failed, iolist_to_binary(io_lib:format("~p", [Reason]))}}
    end.

submit(Vault, Work) ->
    gen_server:cast(?MODULE, {submit, Vault, Work}),
    nil.

schedule(Vault, DelayMs, Work) ->
    gen_server:cast(?MODULE, {schedule, Vault, DelayMs, Work}),
    nil.

-define(MAX_CONCURRENT, 4).

init([]) -> {ok, {#{}, #{}, queue:new(), #{}}}.

handle_call(_, _, State) -> {reply, {error, unsupported}, State}.

handle_cast({schedule, Vault, Delay, Work}, {Current, Pending, Order, Timers} = State) ->
    Deadline = erlang:monotonic_time(millisecond) + Delay,
    case maps:find(Vault, Timers) of
        {ok, {Earlier, _, _}} when Earlier =< Deadline -> {noreply, State};
        Existing ->
            case Existing of
                {ok, {_, Old, _}} -> erlang:cancel_timer(Old);
                error -> ok
            end,
            %% A very distant deadline can be checked again at the VM timer limit.
            DelayMs = min(Delay, 16#ffffffff),
            Ref = erlang:start_timer(DelayMs, self(), Vault),
            {noreply, {Current, Pending, Order, Timers#{Vault => {Deadline, Ref, Work}}}}
    end;
handle_cast({submit, Vault, Work}, {Current, Pending, Order, Timers}) ->
    NextOrder = case maps:is_key(Vault, Pending) orelse maps:is_key(Vault, Current) of
        true -> Order;
        false -> queue:in(Vault, Order)
    end,
    {noreply, start_next({Current, Pending#{Vault => Work}, NextOrder, Timers})}.

handle_info({timeout, Ref, Vault}, {Current, Pending, Order, Timers} = State) ->
    case maps:find(Vault, Timers) of
        {ok, {_, Ref, Work}} ->
            handle_cast({submit, Vault, Work}, {Current, Pending, Order, maps:remove(Vault, Timers)});
        _ -> {noreply, State}
    end;
handle_info({'DOWN', Monitor, process, Pid, _}, {Current, Pending, Order, Timers}) ->
    case [V || {V, Pair} <- maps:to_list(Current), Pair =:= {Pid, Monitor}] of
        [Vault] ->
            %% A wakeup during work requires exactly one more pass.
            Next = case maps:is_key(Vault, Pending) of
                true -> queue:in(Vault, Order);
                false -> Order
            end,
            {noreply, start_next({maps:remove(Vault, Current), Pending, Next, Timers})};
        [] -> {noreply, {Current, Pending, Order, Timers}}
    end;
handle_info(_, State) -> {noreply, State}.

terminate(_, {Current, _, _, _}) ->
    maps:foreach(fun(_, {Pid, _}) -> exit(Pid, shutdown) end, Current).

start_next({Current, Pending, Order, Timers} = State) when map_size(Current) < ?MAX_CONCURRENT ->
    case queue:out(Order) of
        {empty, _} -> State;
        {{value, Vault}, NextOrder} ->
            {Work, NextPending} = maps:take(Vault, Pending),
            start_next({Current#{Vault => spawn_monitor(Work)}, NextPending, NextOrder, Timers})
    end;
start_next(State) -> State.
