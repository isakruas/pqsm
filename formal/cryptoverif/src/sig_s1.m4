m4_dnl Suite 0x01: Ed25519 identity key, assumed EUF-CMA.
m4_define({{SUITENAME}}, {{0x01 (Ed25519)}})
m4_define({{SIGDECL}}, {{(* Identity signature, suite 0x01: Ed25519, deterministic,
   assumed EUF-CMA (existential unforgeability under chosen-message
   attacks, multi-key, with adaptive key corruption). *)
type keyseed [large,fixed].
type pkey [bounded].
type skey [bounded].
type signature [bounded].
proba Psign.
proba Psigncoll.
expand UF_CMA_det_signature(keyseed, pkey, skey, bitstring, signature,
                            skgen, pkgen, sign, check, Psign, Psigncoll).
letfun idcheck(m: bitstring, pk: pkey, sg: signature) = check(m, pk, sg).}})
m4_dnl the identity-key variables of a node, their declaration, generation, public key, signing
m4_define({{IKVARS}}, {{ikseed}})
m4_define({{IKPARAMS}}, {{ikseed_: keyseed}})
m4_define({{IKARGS}}, {{ikseed_}})
m4_define({{IKAT}}, {{ikseed[$1]}})
m4_define({{IKGEN}}, {{ikseed <-R keyseed;
          pkN: pkey <- pkgen(ikseed);}})
m4_define({{IKLEAK}}, {{}})
m4_define({{IKSIGN}}, {{sign($1, skgen(ikseed_))}})
m4_define({{IKSIGNAT}}, {{sign($1, skgen(ikseed[$2]))}})
m4_define({{IKCORRUPT}}, {{ikseed_}})
m4_define({{SIGPROOF}}, {{crypto uf_cma_corrupt(sign) ikseed;}})
