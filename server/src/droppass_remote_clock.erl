-module(droppass_remote_clock).
-export([unix_seconds/0]).

unix_seconds() -> erlang:system_time(second).
