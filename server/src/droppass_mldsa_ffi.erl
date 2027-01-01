-module(droppass_mldsa_ffi).
-export([supported/0, verify/3]).

supported() ->
    lists:member(mldsa87, proplists:get_value(public_keys, crypto:supports(), [])).

verify(Message, Signature, PublicKey) ->
    try crypto:verify(mldsa87, none, Message, Signature, PublicKey) of
        true -> true;
        _ -> false
    catch
        _:_ -> false
    end.
