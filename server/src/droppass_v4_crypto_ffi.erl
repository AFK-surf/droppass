%% Minimal OTP 29 crypto & strict JSON FFI helpers for DropPass Profile 4 (/v4).
-module(droppass_v4_crypto_ffi).

-export([
    mldsa87_supported/0,
    mldsa87_generate_key/0,
    mldsa87_sign/2,
    mldsa87_sign_domain/3,
    mldsa87_verify/3,
    mldsa87_verify_domain/4,
    ct_equal/2,
    base64url_encode/1,
    base64url_decode/1,
    json_decode_strict/1
]).

-define(MLDSA87_PK_LEN, 2592).
-define(MLDSA87_SK_LEN, 4896).
-define(MLDSA87_SIG_LEN, 4627).

domain_message(Ctx, Msg) when is_binary(Ctx), is_binary(Msg), byte_size(Ctx) =< 255 ->
    {ok, <<(byte_size(Ctx)):8, Ctx/binary, Msg/binary>>};
domain_message(_, _) ->
    error.

mldsa87_generate_key() ->
    try
        {Pk, Sk} = crypto:generate_key(mldsa87, []),
        case {byte_size(Pk), byte_size(Sk)} of
            {?MLDSA87_PK_LEN, ?MLDSA87_SK_LEN} -> {ok, {Pk, Sk}};
            _ -> {error, <<"unexpected mldsa87 key dimensions">>}
        end
    catch
        _:_ -> {error, <<"mldsa87 keygen failed">>}
    end.

mldsa87_sign(SecretKey, Message) when is_binary(SecretKey), is_binary(Message) ->
    case byte_size(SecretKey) of
        ?MLDSA87_SK_LEN ->
            try
                Sig = crypto:sign(mldsa87, none, Message, {expandedkey, SecretKey}),
                case byte_size(Sig) of
                    ?MLDSA87_SIG_LEN -> {ok, Sig};
                    _ -> {error, <<"unexpected mldsa87 signature length">>}
                end
            catch
                _:_ -> {error, <<"mldsa87 sign failed">>}
            end;
        _ -> {error, <<"invalid_key">>}
    end;
mldsa87_sign(_, _) ->
    {error, <<"invalid_key">>}.

mldsa87_sign_domain(SecretKey, Ctx, Message) ->
    case domain_message(Ctx, Message) of
        {ok, Framed} -> mldsa87_sign(SecretKey, Framed);
        error -> {error, <<"invalid_context">>}
    end.

mldsa87_verify(PublicKey, Message, Signature) when
    is_binary(PublicKey), is_binary(Message), is_binary(Signature) ->
    case {byte_size(PublicKey), byte_size(Signature)} of
        {?MLDSA87_PK_LEN, ?MLDSA87_SIG_LEN} ->
            try
                crypto:verify(mldsa87, none, Message, Signature, PublicKey) =:= true
            catch
                _:_ -> false
            end;
        _ -> false
    end;
mldsa87_verify(_, _, _) ->
    false.

mldsa87_verify_domain(PublicKey, Ctx, Message, Signature) ->
    case domain_message(Ctx, Message) of
        {ok, Framed} -> mldsa87_verify(PublicKey, Framed, Signature);
        error -> false
    end.

ct_equal(A, B) when is_binary(A), is_binary(B) ->
    case byte_size(A) =:= byte_size(B) of
        true -> crypto:hash_equals(A, B);
        false ->
            _ = crypto:hash_equals(crypto:hash(sha384, A), crypto:hash(sha384, B)),
            false
    end;
ct_equal(_, _) ->
    false.

base64url_encode(Data) when is_binary(Data) ->
    base64:encode(Data, #{mode => urlsafe, padding => false}).

base64url_decode(Encoded) when is_binary(Encoded) ->
    Len = byte_size(Encoded),
    case Len rem 4 of
        1 -> {error, nil};
        Rem ->
            case is_valid_b64url(Encoded) andalso is_canonical_tail(Encoded, Len, Rem) of
                false -> {error, nil};
                true ->
                    try
                        {ok, base64:decode(Encoded, #{mode => urlsafe, padding => false})}
                    catch
                        _:_ -> {error, nil}
                    end
            end
    end;
base64url_decode(_) ->
    {error, nil}.

is_valid_b64url(<<>>) -> true;
is_valid_b64url(<<C, Rest/binary>>) when
    (C >= $A andalso C =< $Z);
    (C >= $a andalso C =< $z);
    (C >= $0 andalso C =< $9);
    C =:= $-;
    C =:= $_ -> is_valid_b64url(Rest);
is_valid_b64url(_) -> false.

is_canonical_tail(_, _, 0) -> true;
is_canonical_tail(Bin, Len, 2) -> (b64val(binary:at(Bin, Len - 1)) band 16#0F) =:= 0;
is_canonical_tail(Bin, Len, 3) -> (b64val(binary:at(Bin, Len - 1)) band 16#03) =:= 0.

b64val(C) when C >= $A, C =< $Z -> C - $A;
b64val(C) when C >= $a, C =< $z -> C - $a + 26;
b64val(C) when C >= $0, C =< $9 -> C - $0 + 52;
b64val($-) -> 62;
b64val($_) -> 63.

%% Duplicate-key-rejecting strict JSON decoder (OTP 27+ stdlib json).
json_decode_strict(Bin) when is_binary(Bin) ->
    Decoders = #{
        object_start => fun(_) -> {[], #{}} end,
        object_push => fun(Key, Value, {Acc, Seen}) ->
            case maps:is_key(Key, Seen) of
                true -> throw(duplicate_key);
                false -> {[{Key, Value} | Acc], Seen#{Key => true}}
            end
        end,
        object_finish => fun({Acc, _Seen}, OldAcc) ->
            {{j_object, lists:reverse(Acc)}, OldAcc}
        end,
        array_start => fun(_) -> [] end,
        array_push => fun(Elem, Acc) -> [Elem | Acc] end,
        array_finish => fun(Acc, OldAcc) ->
            {{j_array, lists:reverse(Acc)}, OldAcc}
        end,
        null => j_null
    },
    try
        {Val, _State, Rest} = json:decode(Bin, ok, Decoders),
        case is_ws(Rest) of
            true -> {ok, norm(Val)};
            false -> {error, <<"trailing_data">>}
        end
    catch
        throw:duplicate_key -> {error, <<"duplicate_key">>};
        _:_ -> {error, <<"invalid_json">>}
    end;
json_decode_strict(_) ->
    {error, <<"invalid_json">>}.

norm(true) -> {j_bool, true};
norm(false) -> {j_bool, false};
norm(j_null) -> j_null;
norm(V) when is_binary(V) -> {j_string, V};
norm(V) when is_integer(V) -> {j_int, V};
norm(V) when is_float(V) -> {j_float, V};
norm({j_object, Pairs}) -> {j_object, [{K, norm(V)} || {K, V} <- Pairs]};
norm({j_array, Elems}) -> {j_array, [norm(E) || E <- Elems]};
norm(Other) -> Other.

is_ws(<<>>) -> true;
is_ws(<<C, Rest/binary>>) when C =:= 32; C =:= 9; C =:= 10; C =:= 13 -> is_ws(Rest);
is_ws(_) -> false.
mldsa87_supported() -> case mldsa87_generate_key() of {ok, _} -> true; _ -> false end.
