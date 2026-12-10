m4_define({{TYPESDECL}}, {{(* ================= common declarations ================= *)

type nodeid [fixed].        (* 32 bytes *)
type suite_t [fixed].       (* uint8 Suite *)
type kind [fixed].          (* uint8 prekey kind *)
type pkid [fixed].          (* uint32 prekey_id *)
type tstamp [fixed].        (* uint64 not_after *)
type seqn [fixed].          (* uint64 sequence *)
type ctype [fixed].         (* uint8 content_type *)
type blen [fixed].          (* uint32 body_length *)
type header [bounded].      (* EnvelopeHeader, 45 bytes *)
type info_t [bounded].
type challenge [large,fixed].   (* 32 random bytes *)
type raddr [bounded].       (* RelayAddress *)
type digest [fixed].        (* SHA-256 output *)
type label [fixed].

const S_OWN: suite_t.       (* the suite of the identity keys of this model *)
const ZERO_ID: nodeid.
const CT_RELAYLIST: ctype.  (* 0x05 *)
const CT_RETNOTICE: ctype.  (* 0x04 *)

(* ---------- identity signatures ---------- *)
SIGDECL

(* ---------- SHA-256, collision resistant ----------
   NodeID = SHA256("PQSM-v1-node-id" || 0x00 || uint8(Suite) || IK): the
   prefix and the suite are fixed for the identity keys of this model.
   SH(successor) is SHA256 of the complete successor field of a Rotation. *)
proba Phash.
expand FixedCollisionResistant_hash_1(pkey, nodeid, NID, Phash).
proba Phash2.
expand FixedCollisionResistant_hash_1(bitstring, digest, SH, Phash2).

}})
m4_define({{ENCDECL}}, {{(* ---------- encodings ----------
   Every signed byte string is "PQSM-v1-" || label || 0x00 || rest, where
   the label is one of prekey, message, retrieve, revocation, rotation,
   successor. No label contains 0x00 and the labels are distinct, so the
   prefix "PQSM-v1-" || label || 0x00 determines the label: sd below is
   injective, and the six contexts are disjoint because the six label
   constants are distinct (CryptoVerif treats distinct constants as
   distinct). Within one context, every field before the last has a size
   fixed by the suite or given by an earlier length field, so each payload
   encoding is injective ([data]). *)
const L_prekey, L_message, L_retrieve, L_revocation, L_rotation, L_successor: label.
fun sd(label, bitstring): bitstring [data].

(* uint8(Suite) || NodeID || uint8(kind) || uint32(prekey_id) || uint64(not_after) || prekey_pk *)
fun pk_pay(suite_t, nodeid, kind, pkid, tstamp, kempk): bitstring [data].
(* EnvelopeHeader || enc || uint8(content_type) || sender || sender_ik || uint64(sequence)
   || uint32(content_length) || content *)
fun msg_pay(header, kemct, ctype, nodeid, pkey, seqn, bitstring): bitstring [data].
(* uint8(Suite) || NodeID || challenge || relay *)
fun ret_pay(suite_t, nodeid, challenge, raddr): bitstring [data].
(* uint8(Suite) || NodeID *)
fun rev_pay(suite_t, nodeid): bitstring [data].
(* uint8(Suite) || NodeID || uint8(new_suite) || new_node_id || SHA256(successor) *)
fun rot_pay(suite_t, nodeid, suite_t, nodeid, digest): bitstring [data].
(* uint8(new_suite) || new_node_id || uint8(Suite) || NodeID *)
fun suc_pay(suite_t, nodeid, suite_t, nodeid): bitstring [data].
(* Successor = new_ik || new_signature *)
fun succ_enc(pkey, signature): bitstring [data].

(* EnvelopeHeader = Outer Header (version 0x01, type 0x01, suite, flags 0x00,
   body_length) || receiver || prekey_kind || prekey_id *)
fun hdr(suite_t, nodeid, kind, pkid, blen): header [data].
(* info = "PQSM-v1-sealed" || 0x00 || uint8(Suite) || receiver || uint8(prekey_kind)
   || uint32(prekey_id) *)
fun info(suite_t, nodeid, kind, pkid): info_t [data].
(* InnerMessage *)
fun inner(ctype, nodeid, pkey, seqn, bitstring, signature): bitstring [data].

(* Lengths: Zc(c) is the string of zeroes of the length of c. The Inner
   Message is 45 + Nik + len(content) + Nsig bytes and body_length is
   37 + Nenc + len(InnerMessage) + Nt: both depend only on len(content). *)
fun Zc(bitstring): bitstring.
fun blen_of(bitstring): blen.   (* applied to Zc(content) *)
}})
m4_define({{KEMDECL_NOASSUMPTION}}, {{(* ---------- HPKE base mode, no assumption needed in this file ---------- *)
type kemseed [large,fixed].
type kempk [bounded].
type kemsk [bounded].
type kemss [large,fixed].
type kemct [bounded].
type kemout [bounded].
proba Pkemcoll.
proba Pctcoll.
expand KEM(kemseed, kempk, kemsk, kemss, kemct, kemout,
           kpkgen, kskgen, kencap, kpair, kdecap, kinjbot, Pkemcoll, Pctcoll).
type keynonce [large,fixed].
type aeadkey [large,fixed].
type aeadnonce [large,fixed].
expand random_split_2(keynonce, aeadkey, aeadnonce, kn).
fun ks(kemss, info_t): keynonce.
expand AEAD_nonce_no_assumption(aeadkey, bitstring, bitstring, header, aeadnonce,
                                aenc, adec, ainjbot).
}})
m4_define({{KEMDECL}}, {{(* ---------- KEM: X-Wing (MLKEM768-X25519), IND-CCA2 ---------- *)
type kemseed [large,fixed].
type kempk [bounded].
type kemsk [bounded].
type kemss [large,fixed].
type kemct [bounded].
type kemout [bounded].
proba Pkem.
proba Pkemcoll.
proba Pctcoll.
expand IND_CCA2_KEM(kemseed, kempk, kemsk, kemss, kemct, kemout,
                    kpkgen, kskgen, kencap, kpair, kdecap, kinjbot, Pkem, Pkemcoll, Pctcoll).

(* ---------- HPKE key schedule (base mode, HKDF-SHA256): a PRF keyed by
   the KEM shared secret, applied to info; its output is (key, base_nonce).
   This is the key-schedule assumption of Alwen et al., "Analysing the
   HPKE standard" (Eurocrypt 2021), justified there (keyschedule.prf.ocv
   in the CryptoVerif distribution) from HKDF-Extract/Expand being PRFs. *)
type keynonce [large,fixed].
type aeadkey [large,fixed].
type aeadnonce [large,fixed].
proba Pprf.
expand PRF_1(kemss, info_t, keynonce, ks, Pprf).
expand random_split_2(keynonce, aeadkey, aeadnonce, kn).

(* ---------- AEAD: ChaCha20Poly1305, IND-CPA and INT-CTXT (nonce-based) ---------- *)
proba Penc.
proba Pencctxt.
expand AEAD_nonce(aeadkey, bitstring, bitstring, header, aeadnonce,
                  aenc, adec, ainjbot, Z, Penc, Pencctxt).
}})
