-module(droppass_remote_clock).
-export([unix_seconds/0, unix_seconds_ceil/0]).

unix_seconds() -> erlang:system_time(second).

unix_seconds_ceil() -> (erlang:system_time(millisecond) + 999) div 1000.
