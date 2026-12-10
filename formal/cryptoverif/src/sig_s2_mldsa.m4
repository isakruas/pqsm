m4_dnl Suite 0x02 composite, ML-DSA-65 assumed EUF-CMA, Ed25519 broken (its private key is public).
m4_define({{SUITENAME}}, {{0x02 (ML-DSA-65 + Ed25519), assuming only ML-DSA-65}})
m4_define({{SIGDECL}}, {{(* Identity signature, suite 0x02: the composite ML-DSA-65 + Ed25519
   of Section "Signatures": the public key is the pair of the component public
   keys, the signature the pair of the component signatures, and Verify
   succeeds iff both component signatures verify.
   Assumption of this file: ML-DSA-65 (hedged, i.e. probabilistic) is
   EUF-CMA. Ed25519 is given NO security assumption: its private key is
   given to the adversary when the identity key is generated, which models
   a complete break of Ed25519 (e.g. by a quantum computer). *)
type kseedM [large,fixed].
type pkM [bounded].
type skM [bounded].
type sigM [bounded].
proba PsignM.
proba PcollM.
expand UF_CMA_proba_signature(kseedM, pkM, skM, bitstring, sigM,
                              skgenM, pkgenM, signM, checkM, PsignM, PcollM).
type kseedE [large,fixed].
type pkE [bounded].
type skE [bounded].
type sigE [bounded].
proba PcollE.
expand det_signature(kseedE, pkE, skE, bitstring, sigE,
                     skgenE, pkgenE, signE, checkE, PcollE).
type pkey [bounded].
type signature [bounded].
fun cpk(pkM, pkE): pkey [data].
fun csig(sigM, sigE): signature [data].
letfun idcheck(m: bitstring, pk: pkey, sg: signature) =
  let cpk(p1: pkM, p2: pkE) = pk in
  (let csig(s1: sigM, s2: sigE) = sg in (checkM(m, p1, s1) && checkE(m, p2, s2)) else false)
  else false.}})
m4_define({{IKVARS}}, {{ikM, ikE}})
m4_define({{IKPARAMS}}, {{ikM_: kseedM, ikE_: kseedE}})
m4_define({{IKARGS}}, {{ikM_, ikE_}})
m4_define({{IKAT}}, {{ikM[$1], ikE[$1]}})
m4_define({{IKGEN}}, {{ikM <-R kseedM;
          ikE <-R kseedE;
          pkN: pkey <- cpk(pkgenM(ikM), pkgenE(ikE));}})
m4_define({{IKLEAK}}, {{, ikE}})
m4_define({{IKSIGN}}, {{csig(signM($1, skgenM(ikM_)), signE($1, skgenE(ikE_)))}})
m4_define({{IKSIGNAT}}, {{csig(signM($1, skgenM(ikM[$2])), signE($1, skgenE(ikE[$2])))}})
m4_define({{IKCORRUPT}}, {{ikM_, ikE_}})
m4_define({{SIGPROOF}}, {{crypto uf_cma_corrupt(signM) ikM;}})
