%% Minimal OTP 29 httpc SSE streaming FFI for optional AFK ID events dialer.
-module(droppass_v4_sse_ffi).

-export([open/3, next/2, cancel/1, monotonic_seconds/0]).

monotonic_seconds() ->
    erlang:monotonic_time(second).

open(UrlBin, BearerBin, LastEventIdBin) when is_binary(UrlBin), is_binary(BearerBin), is_binary(LastEventIdBin) ->
    _ = application:ensure_all_started(inets),
    _ = application:ensure_all_started(ssl),
    Url = binary_to_list(UrlBin),
    BaseHeaders = [
        {"accept", "text/event-stream"},
        {"last-event-id", binary_to_list(LastEventIdBin)}
    ],
    Headers = case byte_size(BearerBin) of
        0 -> BaseHeaders;
        _ -> [{"authorization", "Bearer " ++ binary_to_list(BearerBin)} | BaseHeaders]
    end,
    HttpOpts = [{timeout, infinity}, {connect_timeout, 10000}, {autoredirect, false}],
    Opts = [{sync, false}, {stream, self}, {body_format, binary}],
    case httpc:request(get, {Url, Headers}, HttpOpts, Opts) of
        {ok, ReqId} ->
            receive
                {http, {ReqId, stream_start, _RespHeaders}} -> {ok, ReqId};
                {http, {ReqId, {{_, Status, _}, _RespHeaders, _Body}}} ->
                    {error, iolist_to_binary(io_lib:format("http_~B", [Status]))};
                {http, {ReqId, {error, Reason}}} ->
                    {error, iolist_to_binary(io_lib:format("~p", [Reason]))}
            after 15000 ->
                _ = httpc:cancel_request(ReqId),
                flush_req(ReqId),
                {error, <<"connect_timeout">>}
            end;
        {error, Reason} ->
            {error, iolist_to_binary(io_lib:format("~p", [Reason]))}
    end.

next(ReqId, TimeoutMs) ->
    receive
        {http, {ReqId, stream, Chunk}} when is_binary(Chunk) ->
            {sse_chunk, Chunk};
        {http, {ReqId, stream_end, _Headers}} ->
            sse_end;
        {http, {ReqId, {error, _Reason}}} ->
            sse_end
    after TimeoutMs ->
        {sse_chunk, <<>>}
    end.

cancel(ReqId) ->
    _ = httpc:cancel_request(ReqId),
    flush_req(ReqId),
    nil.

flush_req(ReqId) ->
    receive
        {http, {ReqId, _}} -> flush_req(ReqId);
        {http, {ReqId, _, _}} -> flush_req(ReqId)
    after 0 ->
        ok
    end.
