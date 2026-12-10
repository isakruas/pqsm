---
title: "PQSM: Post-Quantum Sealed Messaging"
abbrev: "PQSM"
category: info

docname: draft-ruas-cfrg-pqsm-latest
submissiontype: IRTF
number:
date:
v: 3
area: "IRTF"
workgroup: "Crypto Forum"
keyword:
 - peer-to-peer
 - post-quantum
 - forward secrecy
 - HPKE

venue:
  group: "Crypto Forum"
  type: "Research Group"
  mail: "cfrg@ietf.org"
  arch: "https://mailarchive.ietf.org/arch/browse/cfrg"
  github: "isakruas/pqsm"
  latest: "https://isakruas.github.io/pqsm/draft-ruas-cfrg-pqsm.html"

author:
  -
    fullname: Isak Ruas
    organization: Nrolabs
    email: isakruas@nrolabs.com
    country: BR

normative:
  RFC2119:
  RFC8174:
  RFC8032:
  RFC9180:
  FIPS203:
    title: "Module-Lattice-Based Key-Encapsulation Mechanism Standard"
    target: https://doi.org/10.6028/NIST.FIPS.203
    author:
      org: National Institute of Standards and Technology
    date: 2024-08
    seriesinfo:
      FIPS: "203"
  I-D.ietf-hpke-pq:
  FIPS180-4:
    title: "Secure Hash Standard (SHS)"
    target: https://doi.org/10.6028/NIST.FIPS.180-4
    author:
      org: National Institute of Standards and Technology
    date: 2015-08
    seriesinfo:
      FIPS: 180-4
  FIPS204:
    title: "Module-Lattice-Based Digital Signature Standard"
    target: https://doi.org/10.6028/NIST.FIPS.204
    author:
      org: National Institute of Standards and Technology
    date: 2024-08
    seriesinfo:
      FIPS: "204"

informative:
  I-D.ietf-hpke-hpke:
  RFC8126:
  RFC9420:
  RFC10073:
  PQXDH:
    title: "The PQXDH Key Agreement Protocol"
    target: https://signal.org/docs/specifications/pqxdh/
    author:
      org: Signal Messenger
    date: 2023

--- abstract

This document specifies Post-Quantum Sealed Messaging (PQSM), an
asynchronous message protocol for peer-to-peer networks in which nodes
exchange messages through untrusted relays. Each PQSM message is
self-contained: it is encrypted with hybrid post-quantum HPKE to a
single-use prekey of the recipient, signed by the sender inside the
encryption so that relays do not learn the sender, and protected against
replay by a signed sequence number. PQSM provides forward secrecy per
message, confidentiality against quantum-capable attackers who record
traffic today, and optional post-quantum authentication, using only
algorithms specified by the IETF and NIST.

--- middle

# Introduction

Many peer-to-peer systems move messages between nodes that are not
online at the same time, through relays operated by third parties.
Such systems need confidentiality and authentication that do not depend
on the relays, and they increasingly need protection against attackers
who record traffic today in order to decrypt it with a quantum computer
later.

PQSM addresses this setting with self-contained messages: no session is
established, and each message can be decrypted and authenticated on its
own. PQSM combines the following existing techniques:

* Hybrid post-quantum key encapsulation, through the HPKE KEMs of
  {{I-D.ietf-hpke-pq}}, which remain secure as long as either the
  post-quantum or the traditional component is secure.

* Signed one-time prekeys, as in {{PQXDH}}: each message is encrypted
  to a key pair that the recipient deletes after use, which gives
  forward secrecy per message without requiring the recipient to be
  online.

* Sealed sender: the sender's identity and signature are inside the
  encrypted part, so relays only learn the recipient.

* Ed25519 {{RFC8032}} signatures, optionally combined with ML-DSA
  {{FIPS204}} for post-quantum authentication.

PQSM does not define any new cryptographic primitive. Unlike
session-based protocols such as MLS {{RFC9420}}, it keeps no state
shared between sender and recipient other than a sequence number, and
therefore does not provide post-compromise security
({{security}}).

# Conventions and Definitions

{::boilerplate bcp14-tagged}

The following notation is used:

* `||` denotes concatenation of byte strings.

* `uint8`, `uint16`, `uint32` and `uint64` denote unsigned integers
  encoded in network byte order (big-endian) on 1, 2, 4 and 8 bytes.

* `SHA256(x)` is the SHA-256 hash {{FIPS180-4}} of the byte string `x`.

* `ZERO_ID` is the byte string of 32 zero bytes.

* String literals in double quotes, such as `"PQSM-v1-node-id"`, denote
  their ASCII encoding, without any terminating byte.

* In structures, `T name[n]` denotes `n` consecutive values of type `T`
  (`n` bytes when `T` is `opaque`). A length expression may refer to
  earlier fields of the same structure and to `body_length`. Structures
  are encoded as the concatenation of their fields, with no padding.

* To "reject" a message means: discard it, do not change any state, and
  do not send any response.

* "Now" is the current time, in seconds since 1970-01-01T00:00:00Z,
  excluding leap seconds.

# Overview

Each node has a long-term identity key pair, used only for signatures.
A node is identified by its Node Identifier ({{node-id}}), a hash of its
identity public key.

A node generates KEM key pairs called prekeys ({{prekeys}}): one signed
prekey, replaced periodically, and a set of one-time prekeys, each used
for at most one message. The node signs every prekey with its identity
key and publishes them to one or more relays.

To send a message to a node B, a node A:

1. obtains from a relay B's identity public key, B's signed prekey and,
   if available, one of B's one-time prekeys, and verifies their
   signatures ({{bundles}});

2. builds an inner message containing A's identity, a sequence number,
   the content and A's signature;

3. encrypts the inner message with HPKE to the one-time prekey, or to
   the signed prekey if no one-time prekey is available, and sends the
   resulting Sealed Message to a relay, addressed to B's Node
   Identifier.

B decrypts the Sealed Message with the corresponding prekey private key,
verifies A's signature and sequence number, and deletes the one-time
prekey private key ({{receiving}}).

# Cipher Suites {#suites}

A suite fixes every algorithm and every size used by a node. It is
identified by a one-byte Suite value.

| Suite | Signature | HPKE KEM | HPKE KDF | HPKE AEAD | Status |
|:-----:|-----------|----------|----------|-----------|:------:|
| 0x01 | Ed25519 | MLKEM768-X25519 (0x647A) | HKDF-SHA256 (0x0001) | ChaCha20Poly1305 (0x0003) | MUST |
| 0x02 | ML-DSA-65 + Ed25519 | MLKEM768-X25519 (0x647A) | HKDF-SHA256 (0x0001) | ChaCha20Poly1305 (0x0003) | SHOULD |
| 0x03 | Ed25519 | MLKEM768-P256 (0x0050) | HKDF-SHA256 (0x0001) | AES-256-GCM (0x0002) | MAY |
| 0x04 | ML-DSA-87 + Ed25519 | MLKEM1024-P384 (0x0051) | HKDF-SHA384 (0x0002) | AES-256-GCM (0x0002) | MAY |
{: #suite-table title="PQSM Suites"}

The KEMs are specified in {{I-D.ietf-hpke-pq}}; the KDFs and AEADs in
{{RFC9180}}. Signature algorithms are specified in {{signatures}}.

Implementations MUST support suite 0x01 and SHOULD support suite 0x02.
Suite 0x02 adds post-quantum authentication. Suite 0x03 uses only
components approved by NIST, for deployments that require them. Suite
0x04 targets a higher security level.

Each suite determines the following sizes, in bytes:

| Suite | Nik | Nsig | Npk | Nenc | Nt |
|:-----:|:---:|:----:|:---:|:----:|:--:|
| 0x01 | 32 | 64 | 1216 | 1120 | 16 |
| 0x02 | 1984 | 3373 | 1216 | 1120 | 16 |
| 0x03 | 32 | 64 | 1249 | 1153 | 16 |
| 0x04 | 2624 | 4691 | 1665 | 1665 | 16 |
{: #size-table title="Sizes determined by each suite"}

Where `Nik` is the size of an identity public key, `Nsig` the size of a
signature, `Npk` the size of a prekey public key (the KEM's `Npk`),
`Nenc` the size of an HPKE encapsulated key and `Nt` the size of an AEAD
authentication tag.

A node supports one or more suites, and has a separate identity key
pair and a separate set of prekeys for each of them. Two nodes can
communicate only through a suite that both support.

# Signatures {#signatures}

`Sign(sk, msg)` and `Verify(pk, msg, sig)` are defined per suite:

Ed25519 (suites 0x01 and 0x03):
: `Sign` is Ed25519 signing {{RFC8032}}, Section 5.1.6. `Verify` is
  Ed25519 verification {{RFC8032}}, Section 5.1.7, using the
  cofactorless equation `[S]B = R + [k]A'`, and rejecting signatures
  whose `S` is not less than the group order; this makes signatures
  non-malleable and makes all implementations agree on which
  signatures are valid. Public keys are 32 bytes and signatures
  64 bytes.

ML-DSA-65 + Ed25519 (suite 0x02), ML-DSA-87 + Ed25519 (suite 0x04):
: The identity key pair is a pair of an ML-DSA key pair {{FIPS204}}, of
  parameter set ML-DSA-65 or ML-DSA-87, and an Ed25519 key pair. The
  public key is `mldsa_pk || ed25519_pk`. `Sign(sk, msg)` is
  `ML-DSA.Sign(mldsa_sk, msg, ctx) || Ed25519.Sign(ed25519_sk, msg)`,
  where ML-DSA is used in its pure form ({{FIPS204}}, Algorithm 2) with
  the context string `ctx = "PQSM-v1"`. `Verify` succeeds if and only
  if both component signatures are valid. ML-DSA-65 public keys and
  signatures are 1952 and 3309 bytes; ML-DSA-87 public keys and
  signatures are 2592 and 4627 bytes.

Every message signed in PQSM includes the Suite value, so a signature
produced for one suite is never valid for another. In particular, an
attacker cannot remove the ML-DSA component of a suite 0x02 signature
and present the remaining Ed25519 signature as a suite 0x01 signature.
This construction is related to, but not the same as, the composite
signatures of {{RFC10073}}.

Implementations SHOULD use the hedged variant of ML-DSA signing
({{FIPS204}}); they MAY use the deterministic variant when no source of
randomness is available.

# Node Identifiers {#node-id}

The Node Identifier of a node, for a suite, is:

~~~
NodeID = SHA256("PQSM-v1-node-id" || 0x00 || uint8(Suite) || IK)
~~~

where `IK` is the node's encoded identity public key for that suite. A
Node Identifier is always 32 bytes.

The value `ZERO_ID` is reserved and is never a valid Node Identifier. A
node whose computed Node Identifier equals `ZERO_ID` MUST generate a new
identity key pair.

# Prekeys {#prekeys}

A prekey is an HPKE KEM key pair of the suite's KEM, generated with the
KEM's `GenerateKeyPair` function. Each prekey has:

* a kind: 0x01 for the signed prekey, 0x02 for a one-time prekey;

* an identifier `prekey_id`, a `uint32` chosen by the owner, unique
  among all prekeys ever generated by the owner for the suite;

* an expiry time `not_after`, a `uint64` in seconds.

A node has exactly one current signed prekey per suite. It SHOULD
replace it at least every 7 days, and MUST NOT give it a `not_after`
more than 29 days in the future; the validity rule below allows 30
days, which leaves one day for clock differences. After replacing a
signed prekey, a node SHOULD keep its private key for no more than 30
days, to receive messages that were in transit, and MUST then delete
it.

A node maintains a set of one-time prekeys per suite. It deletes the
private key of a one-time prekey when it accepts a message encrypted to
it ({{receiving}}), or when the prekey expires.

## Prekey Records

A prekey is published as a Prekey Record:

~~~
struct {
  uint8  kind;
  uint32 prekey_id;
  uint64 not_after;
  opaque prekey_pk[Npk];
  opaque signature[Nsig];
} PrekeyRecord;
~~~

`prekey_pk` is the output of the KEM's `SerializePublicKey`.
`signature` is `Sign(IK_sk, prekey_signed_data)` with:

~~~
prekey_signed_data = "PQSM-v1-prekey" || 0x00 || uint8(Suite)
                     || NodeID || uint8(kind) || uint32(prekey_id)
                     || uint64(not_after) || prekey_pk
~~~

A Prekey Record of a node with identity public key `IK` and Node
Identifier `NodeID` is valid if and only if `kind` is 0x01 or 0x02,
`not_after` is greater than now, `not_after` is not greater than now
plus 2592000 seconds (30 days) if `kind` is 0x01, `prekey_pk` is a
valid public key for the KEM, and
`Verify(IK, prekey_signed_data, signature)` succeeds.

`prekey_pk` is a valid public key for the KEM if and only if it is
`Npk` bytes long, its ML-KEM encapsulation key passes the check of
{{FIPS203}}, Section 7.2, and its traditional component is a valid
public key: any 32-byte string for X25519, and for P-256 and P-384 an
uncompressed point on the curve other than the point at infinity.
Checking only that the KEM's `DeserializePublicKey` succeeds is not
sufficient, since for these KEMs it checks only the length.

The size of a Prekey Record is `13 + Npk + Nsig` bytes.

# Message Format {#format}

## Outer Header {#header}

Every PQSM message starts with an 8-byte Outer Header:

~~~
struct {
  uint8  version;      /* 0x01 */
  uint8  type;
  uint8  suite;
  uint8  flags;        /* 0x00 */
  uint32 body_length;
  opaque body[body_length];
} PqsmMessage;
~~~

* `version`: this document defines version 0x01.

* `type`: one of the following values:

| Value | Message type | Sent by | Sent to |
|:-----:|--------------|---------|---------|
| 0x01 | Sealed Message | Node | Node, through relays |
| 0x02 | Publish | Node | Relay |
| 0x03 | Fetch | Node | Relay |
| 0x04 | Bundle | Relay | Node |
{: #type-table title="PQSM Message Types"}

* `suite`: the suite of the message.

* `flags`: reserved. Senders MUST set it to 0x00.

* `body_length`: the length of `body`.

The total length of a message is exactly `8 + body_length`. A message
whose length is different, whose `version` is not 0x01, whose `type` is
not in {{type-table}}, whose `suite` is not supported, or whose `flags`
is not 0x00, MUST be rejected by any receiver, node or relay.

Every field of every message has either a size fixed by the suite or an
explicit length, so each message has exactly one valid parsing. A
receiver MUST reject a message that contains bytes after the last field
of its body.

## Sealed Message (0x01) {#sealed}

~~~
struct {
  opaque receiver[32];
  uint8  prekey_kind;
  uint32 prekey_id;
  opaque enc[Nenc];
  opaque ciphertext[body_length - 37 - Nenc];
} SealedBody;
~~~

* `receiver`: the Node Identifier of the recipient.

* `prekey_kind`, `prekey_id`: the prekey to which the message is
  encrypted.

* `enc`, `ciphertext`: the HPKE encapsulated key and ciphertext of the
  Inner Message ({{inner}}).

The Envelope Header is the first 45 bytes of a Sealed Message: the Outer
Header, `receiver`, `prekey_kind` and `prekey_id`.

`body_length` MUST be at least `37 + Nenc + Nt + 45 + Nik + Nsig`.

## Inner Message {#inner}

The plaintext of a Sealed Message is an Inner Message:

~~~
struct {
  uint8  content_type;
  opaque sender[32];
  opaque sender_ik[Nik];
  uint64 sequence;
  uint32 content_length;
  opaque content[content_length];
  opaque signature[Nsig];
} InnerMessage;
~~~

* `content_type`: 0x01 (Data), 0x02 (Acknowledgment) or 0x03 (Data
  Request).

* `sender`: the Node Identifier of the sender.

* `sender_ik`: the identity public key of the sender.

* `sequence`: the sender's sequence number ({{sequence}}).

* `content`: the content, whose structure depends on `content_type`.

* `signature`: `Sign(sender_ik_sk, message_signed_data)`, with:

~~~
message_signed_data = "PQSM-v1-message" || 0x00 || EnvelopeHeader
                      || enc || uint8(content_type) || sender
                      || sender_ik || uint64(sequence)
                      || uint32(content_length) || content
~~~

The signature covers the Envelope Header and `enc`. It is therefore
bound to the recipient and to this particular encryption: a recipient
cannot re-encrypt a signed Inner Message to a third party and present it
as sent by the original sender.

The size of an Inner Message is `45 + Nik + content_length + Nsig`.

The contents are:

Data (0x01):
: `opaque data_id[32]` followed by the payload, which is the rest of
  `content`. `content_length` MUST be at least 32. `data_id`
  identifies the data; in an answer to a Data Request it is the
  requested identifier.

Acknowledgment (0x02):
: `uint64 acked_sequence`, `opaque message_hash[32]` and `uint8
  status`. `content_length` MUST be 41. An Acknowledgment answers an
  accepted Data message or, with status Not Found, an accepted Data
  Request. `acked_sequence` is the `sequence` of the answered Inner
  Message and `message_hash` is `SHA256` of the complete Sealed Message
  that carried it. `status` is
  0x00 (Success), 0x01 (Processing Error) or 0x02 (Not Found).

Data Request (0x03):
: `opaque data_id[32]`. `content_length` MUST be 32.

## Publish (0x02) {#publish}

~~~
struct {
  opaque ik[Nik];
  PrekeyRecord signed_prekey;
  uint16 count;
  PrekeyRecord one_time_prekeys[count];
} PublishBody;
~~~

`body_length` MUST be `Nik + 2 + (count + 1) * (13 + Npk + Nsig)`.
`signed_prekey` MUST have kind 0x01 and every element of
`one_time_prekeys` MUST have kind 0x02. A relay MUST reject a Publish
that does not meet these rules.

## Fetch (0x03) {#fetch}

~~~
struct {
  opaque node_id[32];
} FetchBody;
~~~

`body_length` MUST be 32.

## Bundle (0x04) {#bundle}

~~~
struct {
  opaque ik[Nik];
  PrekeyRecord signed_prekey;
  uint8 has_one_time_prekey;
  PrekeyRecord one_time_prekey[has_one_time_prekey];
} BundleBody;
~~~

`has_one_time_prekey` MUST be 0 or 1, and `body_length` MUST be
`Nik + 1 + (1 + has_one_time_prekey) * (13 + Npk + Nsig)`.

# Encryption {#encryption}

The Inner Message is encrypted with HPKE in base mode ({{RFC9180}},
Section 6.1), using the single-shot API, with the KEM, KDF and AEAD of
the suite. For the KDFs of this document, this is identical to base
mode in {{I-D.ietf-hpke-hpke}}, on which {{I-D.ietf-hpke-pq}} builds:

~~~
info = "PQSM-v1-sealed" || 0x00 || uint8(Suite) || receiver
       || uint8(prekey_kind) || uint32(prekey_id)
aad  = EnvelopeHeader
enc, ciphertext = SealBase(prekey_pk, info, aad, InnerMessage)
InnerMessage = OpenBase(enc, prekey_sk, info, aad, ciphertext)
~~~

The Envelope Header contains `body_length`, which the sender computes as
`37 + Nenc + len(InnerMessage) + Nt` before encrypting. The signature of
the Inner Message covers `enc` ({{inner}}), so the sender first
generates `enc` and the HPKE context with `SetupBaseS`, then signs, then
seals the Inner Message with the context's `Seal` function, exactly
once; this is equivalent to `SealBase`.

A sender MUST use a new HPKE encapsulation for each message, and MUST
NOT use an HPKE context to encrypt more than one message.

# Sequence Numbers {#sequence}

Each node has one sequence counter per suite. The `sequence` of each
Inner Message a node sends MUST be strictly greater than the `sequence`
of every Inner Message it previously sent with the same identity key,
including across restarts. A node can meet this requirement by
persisting its counter, or by deriving it from a clock that never goes
backwards. A node MUST NOT send a `sequence` greater than 2^64 - 1;
after sending the value 2^64 - 1, it MUST generate a new identity key
pair before sending again.

# Node State

For each supported suite, a node holds:

* its identity key pair and Node Identifier;

* its signed prekeys and one-time prekeys that have not been deleted,
  with their private keys;

* its sequence counter;

* a peer table, mapping a Node Identifier to a peer record containing
  the peer's identity public key and `last_sequence`, the `sequence` of
  the last Inner Message accepted from that peer.

A node MUST NOT delete a peer record or decrease its `last_sequence`,
including across restarts: replay protection ({{security}}) depends on
it.

# Receiving a Sealed Message {#receiving}

A node processing a received byte string `M` MUST perform the following
steps, in this order. If any step says to reject, the node rejects the
message and stops.

1. If `M` is shorter than 8 bytes, or its Outer Header is not valid
   ({{header}}), reject.

2. If `type` is 0x04, process the message as a Bundle
   ({{processing-bundle}}) instead. Otherwise, if `type` is not 0x01,
   reject.

3. If `body_length` is less than `37 + Nenc + Nt + 45 + Nik + Nsig`,
   reject. Parse the Sealed Message.

4. If `receiver` is not the node's own Node Identifier for `suite`,
   reject.

5. If the node holds no prekey private key of kind `prekey_kind` and
   identifier `prekey_id` for `suite`, reject.

6. Compute `info` and `aad` and decrypt the Inner Message with
   `OpenBase` ({{encryption}}). If decryption fails, reject.

7. If the plaintext is shorter than `45 + Nik + Nsig` bytes, reject.
   (After step 3 this cannot occur with the AEADs of this document;
   the check is kept for robustness.)
   Parse the Inner Message. If `content_type` is not 0x01, 0x02 or
   0x03, if the plaintext length is not
   `45 + Nik + content_length + Nsig`, or if `content_length` does not
   meet the constraint of `content_type`, reject.

8. If `sender` is not `SHA256("PQSM-v1-node-id" || 0x00 ||
   uint8(suite) || sender_ik)`, or `sender` is `ZERO_ID` or the node's
   own Node Identifier, reject.

9. If `Verify(sender_ik, message_signed_data, signature)` fails,
   reject.

10. If the peer table has a record for `sender` and `sequence` is not
    greater than its `last_sequence`, reject.

11. If `content_type` is Acknowledgment and `status` is not 0x00, 0x01
    or 0x02, reject. If the peer table has no record for `sender` and
    the node's limit on the rate of creation of new peer records
    ({{security}}) is exceeded, reject.

12. Accept the message:

    * If `prekey_kind` is 0x02, delete the private key of the one-time
      prekey `prekey_id`.

    * Create the peer record for `sender` with `sender_ik`, if it does
      not exist, and set its `last_sequence` to `sequence`.

    * Deliver `sender`, `content_type` and `content` to the
      application.

A node changes its state only in step 12. A rejected message therefore
never changes the state, and each Inner Message is accepted at most once
({{security}}).

Since a Node Identifier is the hash of the identity public key, and
assuming that SHA-256 is collision resistant, an existing peer record
always contains the same identity public key as any later accepted
message from that peer.

# Relays and Prekey Distribution {#bundles}

## Relay Behavior

A relay stores Prekey Records and forwards Sealed Messages. Relays are
not trusted for any security property of PQSM.

On receiving a Publish message, a relay MUST compute `NodeID` from
`suite` and `ik`, and MUST discard every Prekey Record that is not valid
for that `ik` and `NodeID`. It then stores `ik` for that node. It
stores the valid signed prekey if it stores no signed prekey for that
node, or if its `not_after` is later than that of the signed prekey it
currently stores for that node. It then processes the valid one-time
prekeys in order, storing each one whose `prekey_id` it has not stored
for that node before, including earlier in the same Publish.

On receiving a Fetch message for a Node Identifier and suite for which
it stores a signed prekey, a relay answers with a Bundle containing the
identity public key, the signed prekey and, if it has one, a one-time
prekey. A relay MUST remove a one-time prekey from its storage when it
includes it in a Bundle, and MUST NOT include the same one-time prekey
in two Bundles. A relay MUST NOT include in a Bundle a Prekey Record
whose `not_after` is not greater than now, and SHOULD delete such
records; it MAY forget the `prekey_id` of a one-time prekey after its
`not_after`. A relay that stores no unexpired signed prekey for that
node does not answer.

A relay forwards each Sealed Message towards the node identified by its
`receiver`. A relay MUST reject a Sealed Message whose `body_length` is
less than `37 + Nenc + Nt + 45 + Nik + Nsig`. It MAY store Sealed
Messages for nodes that are offline. A relay MUST NOT modify a message.

How a node retrieves the Sealed Messages stored for it is outside the
scope of this document. Retrieval SHOULD be authenticated, for example
by a signature of the node's identity key over a challenge chosen by
the relay; otherwise any party can retrieve, and thereby suppress,
another node's messages.

## Processing a Bundle {#processing-bundle}

A Bundle answers the Fetch for Node Identifier
`N = SHA256("PQSM-v1-node-id" || 0x00 || uint8(suite) || ik)` and suite
`suite`, where `suite` and `ik` are those of the Bundle. A Fetch is
outstanding from when the node sends it until a Bundle answering it is
accepted; a rejected Bundle does not change this. A node MAY consider
a Fetch no longer outstanding after a local timeout.

A node MUST reject a Bundle unless it answers an outstanding Fetch, its
signed prekey is a valid Prekey Record of kind 0x01, and its one-time
prekey, if present, is a valid Prekey Record of kind 0x02
({{prekeys}}).

## Sending a Sealed Message

To send content to node `N`, a sender:

1. obtains a valid Bundle for `N`;

2. selects the one-time prekey of the Bundle if there is one and the
   sender has not already encrypted a message to it, and the signed
   prekey otherwise;

3. increments its sequence counter, builds the Inner Message and
   encrypts it ({{encryption}}).

A sender MUST NOT encrypt two messages to the same one-time prekey. To
this end, a sender remembers, for each one-time prekey it has encrypted
a message to, the suite, the recipient's Node Identifier and the
`prekey_id`; it MAY forget an entry after the prekey's `not_after`. A
sender MAY reuse the signed prekey of a Bundle for several messages
until its `not_after`.

# Message Exchanges

* A node SHOULD answer a Data Request with a Data message whose
  `data_id` is the requested identifier, or with an Acknowledgment with
  status Not Found.

* A node MAY answer an accepted Data message with an Acknowledgment.
  Nodes MUST NOT acknowledge an Acknowledgment, and MUST NOT send any
  response to a rejected message.

* To answer, a node obtains a Bundle of the sender, using the Node
  Identifier of the accepted Inner Message.

# Transport

Over a stream transport such as TCP, each PQSM message is preceded by
its length as a `uint32`. Over a datagram transport such as UDP, each
datagram carries exactly one PQSM message; a message that does not fit
in one datagram MUST be sent over a stream transport.

Implementations MUST accept messages with a `body_length` up to 65535
bytes, and MAY accept larger ones. A node SHOULD split its one-time
prekeys over several Publish messages so that each `body_length` is at
most 65535. How relays discover each other and
route messages is outside the scope of this document.

# Security Considerations {#security}

The properties below assume that the HPKE construction of each suite is
IND-CCA2 secure, which {{I-D.ietf-hpke-pq}} argues holds as long as
either the post-quantum or the traditional component of the KEM is
secure; that the signature scheme is strongly unforgeable (for hybrid
suites, as long as either component is); and that SHA-256 is collision
resistant.

Confidentiality:
: The content of a Sealed Message can only be read with the private key
  of the prekey it is encrypted to. Because the KEMs are hybrid, an
  attacker who records messages today and later obtains a quantum
  computer cannot decrypt them, as long as ML-KEM is secure.

Forward secrecy:
: Once the recipient has deleted the private key of a prekey, a message
  encrypted to it remains confidential even if all the recipient's
  other keys are later compromised. For one-time prekeys, this happens
  when the message is accepted; for signed prekeys, at the latest 30
  days after the prekey is replaced. Messages encrypted to a signed
  prekey therefore have weaker forward secrecy, and nodes SHOULD
  publish enough one-time prekeys to cover their expected traffic.

Authentication:
: A node accepts an Inner Message with sender `S` only if it carries a
  valid signature under the identity key whose hash is `S`. The
  signature covers the recipient's Node Identifier and the encapsulated
  key, which prevents its reuse in another Sealed Message. Prekeys are
  signed, so a relay cannot substitute its own prekey. With suites 0x02
  and 0x04, authentication also resists quantum-capable attackers, as
  long as ML-DSA is secure.

Replay protection:
: A node accepts an Inner Message only if its signed `sequence` is
  greater than that of every Inner Message previously accepted from the
  same sender. A replayed Sealed Message is therefore rejected, and a
  message to a one-time prekey cannot even be decrypted a second time.
  HPKE itself does not protect against replay ({{I-D.ietf-hpke-hpke}});
  PQSM uses a new HPKE context for every message.

Sender privacy:
: Relays see the recipient, the prekey identifier, the size and the
  timing of each Sealed Message, but not the sender, which is only
  inside the encryption. A relay can still link the node that fetched a
  one-time prekey to the Sealed Message that uses it, for example
  through network addresses; senders that need stronger anonymity
  SHOULD fetch Bundles and send messages through an anonymity network.

The first message accepted from a peer is trusted on first use: PQSM
binds a Node Identifier to an identity key, but not to any real-world
identity. Applications that need such a binding MUST distribute Node
Identifiers through an authenticated channel.

PQSM does not provide post-compromise security: an attacker who obtains
a node's identity private key can impersonate it until the node stops
using that key, and an attacker who obtains its prekey private keys can
decrypt the messages encrypted to them that the node has not yet
received. Applications that need post-compromise security should use a
session protocol with continuous key updates, such as MLS {{RFC9420}}.

A relay can drop, delay or reorder messages, and can withhold one-time
prekeys so that senders fall back to the signed prekey. It cannot make
a node accept a modified or replayed message. A relay that hands out
the same one-time prekey twice only causes the second message to be
rejected, since the recipient deletes the private key after the first.

Because sequence numbers must strictly increase, a message that a relay
delays past a later message from the same sender is rejected at step
10, and the sender is not informed. If it was encrypted to a one-time
prekey, that private key is not deleted until the prekey expires.
Applications that need reliable delivery SHOULD agree that recipients
acknowledge every accepted Data message, and SHOULD resend
unacknowledged content in a new message.

A node never deletes peer records, so an attacker who creates many
identities can make it store many records. Implementations SHOULD limit
the rate at which they create new peer records, and reject messages
from unknown senders when the limit is exceeded (step 11 of
{{receiving}}).

Some implementations of the MLKEM768-X25519 KEM reject an encapsulated
key whose X25519 component produces an all-zero shared secret, and
others do not. Only a malicious sender can produce such a message; a
receiver either rejects it at step 6 or processes it normally, and
neither case affects the security of other messages.

A recipient decrypts a Sealed Message before it can authenticate the
sender, so an attacker can make it perform one decapsulation and one
decryption per message without knowing any key. A recipient never
changes its state for a message that fails authentication: in
particular, it does not delete a one-time prekey, so an attacker cannot
exhaust one-time prekeys by sending forged messages.

Nodes SHOULD store private keys in protected storage, such as a hardware
security module, when available.

# IANA Considerations

IANA is requested to create a new registry group "Post-Quantum Sealed
Messaging (PQSM)" with the following registries, all using the
"Specification Required" policy {{RFC8126}}.

PQSM Message Types:
: Initial contents in {{type-table}}. Values 0x00 and 0xFF are reserved.

PQSM Suites:
: Initial contents in {{suite-table}} and {{size-table}}. Value 0x00 is
  reserved.

PQSM Content Types:
: 0x01 Data, 0x02 Acknowledgment, 0x03 Data Request. Value 0x00 is
  reserved.

--- back

# Acknowledgments
{:numbered="false"}

The author thanks the members of the Crypto Forum Research Group for
their feedback.
