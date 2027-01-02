%% Minimal OTP 29 crypto & strict JSON FFI helpers for DropPass Profile 4 (/v4).
-module(droppass_v4_crypto_ffi).

-export([
    mldsa87_sign/2,
    mldsa87_sign_domain/3,
    mldsa87_verify_domain/4,
    json_decode_strict/1
]).

-define(MLDSA87_PK_LEN, 2592).
-define(MLDSA87_SK_LEN, 4896).
-define(MLDSA87_SIG_LEN, 4627).

domain_message(Ctx, Msg) when is_binary(Ctx), is_binary(Msg), byte_size(Ctx) =< 255 ->
    {ok, <<(byte_size(Ctx)):8, Ctx/binary, Msg/binary>>};
domain_message(_, _) ->
    error.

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
