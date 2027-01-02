-module(open_loop_s3_ffi).
-export([request/6, log_failure/1]).

request(Method, Url, Headers, Body, ConnectMs, RequestMs) ->
    Deadline = erlang:monotonic_time(millisecond) + RequestMs,
    {Result, Connection} = open_loop_s3_http:exchange(
        none, Method, Url, Headers, Body, ConnectMs, Deadline),
    open_loop_s3_http:close(Connection),
    Result.

log_failure(Category) ->
    logger:warning("S3 transport failure: ~p", [Category]).
