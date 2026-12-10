%% Non-durable, process-owned subscriptions for single-instance deployments.
-module(droppass_bus_ffi).
-behaviour(gen_server).

-export([start/0, subscribe/2, publish/2]).
-export([init/1, handle_call/3, handle_cast/2, handle_info/2]).

start() ->
    case gen_server:start_link({local, ?MODULE}, ?MODULE, [], []) of
        {ok, Pid} -> {ok, {started, Pid, nil}};
        {error, Reason} ->
            {error, {init_failed, iolist_to_binary(io_lib:format("~p", [Reason]))}}
    end.

subscribe(Vault, Handler) -> gen_server:call(?MODULE, {subscribe, Vault, self(), Handler}).
publish(Vault, Sequence) -> gen_server:cast(?MODULE, {publish, Vault, Sequence}), nil.

init([]) -> {ok, #{}}.

handle_call({subscribe, Vault, Pid, Handler}, _, Members) ->
    Ref = erlang:monitor(process, Pid),
    {reply, {ok, nil}, Members#{Ref => {Vault, Handler}}}.

handle_cast({publish, Vault, Sequence}, Members) ->
    Payload = integer_to_binary(Sequence),
    maps:foreach(fun
        (_, {MemberVault, Handler}) when MemberVault =:= Vault -> Handler(Payload);
        (_, _) -> ok
    end, Members),
    {noreply, Members}.

handle_info({'DOWN', Ref, process, _, _}, Members) ->
    {noreply, maps:remove(Ref, Members)}.
