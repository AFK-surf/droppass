-module(droppass_redis_test_ffi).
-export([with_broker/2]).

with_broker(Conflict, Subscribe) ->
    {ok, Listen} = gen_tcp:listen(0, [binary, {active, false}, {ip, {127,0,0,1}}]),
    {ok, Port} = inet:port(Listen),
    Url = <<"redis://127.0.0.1:", (integer_to_binary(Port))/binary>>,
    Broker = spawn_link(fun() -> serve(Listen) end),
    try
        %% Force the second registration to fail after the first succeeds.
        true = register(droppass_redis_subscriber, Broker),
        try Conflict(Url) after unregister(droppass_redis_subscriber) end,
        undefined = whereis(droppass_redis_command),
        Subscribe(Url)
    after
        gen_tcp:close(Listen)
    end.

serve(Listen) ->
    FailedCmd = handshake(Listen),
    FailedSub = handshake(Listen),
    {error, closed} = gen_tcp:recv(FailedCmd, 0, 5000),
    {error, closed} = gen_tcp:recv(FailedSub, 0, 5000),
    Cmd = handshake(Listen),
    Sub = subscribe(Listen),
    ok = gen_tcp:send(Sub, [message(<<255>>), message(binary:copy(<<"x">>, 4097)),
                            message(<<"before">>)]),
    ok = gen_tcp:close(Sub),
    Reconnected = subscribe(Listen),
    ok = gen_tcp:send(Reconnected, message(<<"after">>)),
    {error, closed} = gen_tcp:recv(Cmd, 0, 5000).

handshake(Listen) ->
    {ok, Socket} = gen_tcp:accept(Listen, 5000),
    expect(Socket, [<<"PING">>]),
    ok = gen_tcp:send(Socket, <<"+PONG\r\n">>),
    Socket.

subscribe(Listen) ->
    Socket = handshake(Listen),
    expect(Socket, [<<"SUBSCRIBE">>, <<"events">>]),
    ok = gen_tcp:send(Socket, <<"*3\r\n$9\r\nsubscribe\r\n$6\r\nevents\r\n:1\r\n">>),
    Socket.

expect(Socket, Parts) ->
    Frame = redis_resp:encode(Parts),
    {ok, Frame} = gen_tcp:recv(Socket, byte_size(Frame), 5000).

message(Bytes) ->
    redis_resp:encode([<<"message">>, <<"events">>, Bytes]).
