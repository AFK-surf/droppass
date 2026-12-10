-module(open_loop_s3_ffi).
-export([amz_date/0, request/6, log_failure/1]).

amz_date() ->
    {{Y, M, D}, {H, Min, S}} = calendar:universal_time(),
    iolist_to_binary(io_lib:format("~4..0B~2..0B~2..0BT~2..0B~2..0B~2..0BZ",
                                  [Y, M, D, H, Min, S])).

request(Method, Url, Headers, Body, ConnectMs, RequestMs) ->
    Deadline = erlang:monotonic_time(millisecond) + RequestMs,
    {Result, Connection} = open_loop_s3_http:exchange(
        none, Method, Url, Headers, Body, ConnectMs, Deadline),
    open_loop_s3_http:close(Connection),
    Result.

log_failure(Category) ->
    logger:warning("S3 transport failure: ~p", [Category]).
