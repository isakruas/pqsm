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
  RFC4648:
  RFC5952:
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
  RFC7942:
  RFC8126:
  RFC9420:
  RFC9580:
  RFC10073:
  I-D.ietf-openpgp-pqc:
  DOUBLE-RATCHET:
    title: "The Double Ratchet Algorithm"
    target: https://signal.org/docs/specifications/doubleratchet/
    author:
      org: Signal Messenger
    date: 2016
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
algorithms specified by the IETF and NIST. A node can revoke or replace
its identity key with a signed message that any party can verify.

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

* Signed retirement of identity keys: a node declares that its identity
  key is revoked, or replaced by a new one, in a message that any party
  can verify and that relays distribute ({{retirement}}).

PQSM does not define any new cryptographic primitive.

## Motivation and Relation to Other Protocols {#motivation}

PQSM is intended for systems in which a node cannot rely on a session
with each of its peers: nodes exchange messages rarely and with many
different peers, are seldom online at the same time, and receive
messages from relays late, out of order or more than once. In such
systems, a protocol that needs both ends to keep a session state in
step fails when messages do not arrive in order, or when one end has
to restore its state from a backup. Examples are:

* Data exchange between organizations through message brokers or
  queues that a third party operates: each system sends records to
  many others, the broker can delay or redeliver them, and the broker
  must learn neither the content nor which system sent it.

* Devices in the field, such as sensors or remote stations, that are
  connected only from time to time over unreliable IP links, and that
  exchange messages with a central system and with each other through
  relays.

* Networks of independent relays that store messages for nodes which
  are offline, where a node fetches what was addressed to it when it
  is next connected.

The first is the main use case of this document.

A PQSM message therefore depends on no earlier message. The state that
a recipient keeps for a sender is its identity key, the last sequence
number and its retirement status, which the recipient must not lose;
the only state shared through relays is the recipient's prekeys.

Existing protocols cover parts of this:

* OpenPGP {{RFC9580}}, with its post-quantum algorithms
  {{I-D.ietf-openpgp-pqc}}, also needs no session. It encrypts to a
  long-term key, so it has no forward secrecy, and it does not hide the
  sender from the parties that carry the message.

* The Signal protocols ({{PQXDH}} followed by the Double Ratchet
  {{DOUBLE-RATCHET}}) and MLS {{RFC9420}} provide forward secrecy and
  recover from a compromise at each message, but they do so with a
  session state at both ends. The first message of {{PQXDH}}, before
  any session exists, is close to a PQSM message.

* HPKE {{RFC9180}} with the KEMs of {{I-D.ietf-hpke-pq}} is the
  encryption that PQSM uses. HPKE alone defines no prekeys, no sender
  authentication for these KEMs, no replay protection and no key
  distribution.

PQSM is the combination of these parts for the case without sessions.
This has a cost, which a session protocol does not have:

* Each message carries a KEM encapsulation, the sender's identity key
  and a signature: at least 1322 bytes for suite 0x01 and 6583 bytes for
  suite 0x02 ({{transport}}).

* A sender needs a new one-time prekey of the recipient for each
  message, which it fetches from a relay; without one, the message has
  weaker forward secrecy ({{security}}).

* Recovery from a compromise happens when keys are replaced, not at
  each message ({{security}}).

* Messages are signed, so a recipient can prove to a third party what
  a sender sent ({{security}}).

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
key and publishes them to the relays of its relay list, where it also
retrieves the messages addressed to it ({{node-relays}}). Nodes learn
each other's Node Identifier and relays from a Contact
({{contacts}}).

To send a message to a node B, a node A:

1. obtains from one of B's relays B's identity public key, B's signed
   prekey and, if available, one of B's one-time prekeys, and verifies
   their signatures ({{bundles}});

2. builds an inner message containing A's identity, a sequence number,
   the content and A's signature;

3. encrypts the inner message with HPKE to the one-time prekey, or to
   the signed prekey if no one-time prekey is available, and sends the
   resulting Sealed Message, addressed to B's Node Identifier, to the
   relay that gave it B's prekeys.

B retrieves the Sealed Message from the relay, decrypts it with the
corresponding prekey private key, verifies A's signature and sequence
number, and deletes the one-time prekey private key ({{receiving}}).

A node that stops using an identity key, because it replaces it or
because the private key may have been exposed, retires it with a signed
Revocation or Rotation message ({{retirement}}). Relays then stop
distributing its prekeys, and other nodes stop accepting messages signed
with it and stop sending messages to it.

# Cipher Suites {#suites}

A suite fixes every algorithm and every size used by a node. It is
identified by a one-byte Suite value.

| Suite | Signature | HPKE KEM | HPKE KDF | HPKE AEAD | Status |
|:-----:|-----------|----------|----------|-----------|:------:|
| 0x01 | Ed25519 | MLKEM768-X25519 (0x647A) | HKDF-SHA256 (0x0001) | ChaCha20Poly1305 (0x0003) | MUST |
| 0x02 | ML-DSA-65 + Ed25519 | MLKEM768-X25519 (0x647A) | HKDF-SHA256 (0x0001) | ChaCha20Poly1305 (0x0003) | SHOULD |
{: #suite-table title="PQSM Suites"}

The KEM is specified in {{I-D.ietf-hpke-pq}}; the KDF and the AEAD in
{{RFC9180}}. Signature algorithms are specified in {{signatures}}.

Implementations MUST support suite 0x01 and SHOULD support suite 0x02.
Suite 0x02 adds post-quantum authentication. Other suites, for example
with other KEMs of {{I-D.ietf-hpke-pq}}, can be registered later
({{iana}}).

Each suite determines the following sizes, in bytes:

| Suite | Nik | Nsig | Npk | Nenc | Nt |
|:-----:|:---:|:----:|:---:|:----:|:--:|
| 0x01 | 32 | 64 | 1216 | 1120 | 16 |
| 0x02 | 1984 | 3373 | 1216 | 1120 | 16 |
{: #size-table title="Sizes determined by each suite"}

Where `Nik` is the size of an identity public key, `Nsig` the size of a
signature, `Npk` the size of a prekey public key (the KEM's `Npk`),
`Nenc` the size of an HPKE encapsulated key and `Nt` the size of an AEAD
authentication tag.

A node supports one or more suites. Each of its identity key pairs
belongs to one suite and has its own set of prekeys. A node normally
uses one identity key per suite; it has more than one of the same
suite while it replaces one with a successor of that suite
({{retirement}}). Two nodes
can communicate only through a suite in which both have an identity
key.

# Signatures {#signatures}

`Sign(sk, msg)` and `Verify(pk, msg, sig)` are defined per suite:

Ed25519 (suite 0x01):
: `Sign` is Ed25519 signing {{RFC8032}}, Section 5.1.6. `Verify` is
  Ed25519 verification {{RFC8032}}, Section 5.1.7, using the
  cofactorless equation `[S]B = R + [k]A'`, and rejecting signatures
  whose `S` is not less than the group order; this makes signatures
  non-malleable and makes all implementations agree on which
  signatures are valid. Public keys are 32 bytes and signatures
  64 bytes.

ML-DSA-65 + Ed25519 (suite 0x02):
: The identity key pair is a pair of an ML-DSA key pair {{FIPS204}}, of
  parameter set ML-DSA-65, and an Ed25519 key pair. The
  public key is `mldsa_pk || ed25519_pk`. `Sign(sk, msg)` is
  `ML-DSA.Sign(mldsa_sk, msg, ctx) || Ed25519.Sign(ed25519_sk, msg)`,
  where ML-DSA is used in its pure form ({{FIPS204}}, Algorithm 2) with
  the context string `ctx = "PQSM-v1"`. `Verify` succeeds if and only
  if both component signatures are valid. ML-DSA-65 public keys and
  signatures are 1952 and 3309 bytes.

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

The Node Identifier of an identity key `IK` of suite `Suite` is:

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
  among all prekeys ever generated by the owner for the identity key;
  a node that has no unused value left replaces its identity key with
  a Rotation ({{retirement}});

* an expiry time `not_after`, a `uint64` in seconds.

A node has exactly one current signed prekey per identity key that is
not retired. It SHOULD
replace it at least every 7 days, and MUST NOT give it a `not_after`
more than 29 days in the future; the validity rule below allows 30
days, which leaves one day for clock differences. After replacing a
signed prekey, a node keeps its private key to receive messages that
were in transit. It MUST delete the private key of a signed prekey no
later than 30 days after it replaced the prekey, and no later than 30
days after the prekey's `not_after`, whichever comes first.

A node maintains a set of one-time prekeys per identity key, and MUST
NOT give one a `not_after` more than 29 days in the future. It MUST
delete the private key of a one-time prekey when it accepts a message
encrypted to it ({{receiving}}), and no later than two days after the
prekey's `not_after`; the two days allow for a message sent just
before `not_after` to be retrieved ({{retrieval}}) and for clock
differences.

## Prekey Records {#prekey-records}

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
plus 2592000 seconds (30 days), `prekey_pk` is a
valid public key for the KEM, and
`Verify(IK, prekey_signed_data, signature)` succeeds.

`prekey_pk` is a valid public key for the KEM if and only if it is
`Npk` bytes long and its ML-KEM encapsulation key passes the check of
{{FIPS203}}, Section 7.2. Its X25519 component can be any 32-byte
string. Checking only that the KEM's `DeserializePublicKey` succeeds is
not sufficient, since for this KEM it checks only the length.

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
| 0x05 | Revocation | Node, Relay | Relay, Node |
| 0x06 | Rotation | Node, Relay | Relay, Node |
| 0x07 | Retrieve Request | Node | Relay |
| 0x08 | Challenge | Relay | Node |
| 0x09 | Retrieve | Node | Relay |
| 0x0A | Retrieval End | Relay | Node |
| 0x0B | Retrieval Ack | Node | Relay |
{: #type-table title="PQSM Message Types"}

* `suite`: the suite of the message.

* `flags`: reserved. Senders MUST set it to 0x00.

* `body_length`: the length of `body`.

The total length of a message is exactly `8 + body_length`. A message
whose length is different, whose `version` is not 0x01, whose `type` is
not in {{type-table}}, whose `suite` is not supported, or whose `flags`
is not 0x00, MUST be rejected by any receiver, node or relay.

Every field of every message has a size that is fixed by the suite,
given by an earlier field of the message, or determined by
`body_length`, so each message has exactly one valid parsing. A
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

* `content_type`: 0x01 (Data), 0x02 (Acknowledgment), 0x03 (Data
  Request), 0x04 (Retirement Notice) or 0x05 (Relay List).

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

Retirement Notice (0x04):
: a complete Revocation or Rotation message ({{revocation}},
  {{rotation}}), including its Outer Header. `content_length` MUST be
  at least 8. The `suite` of the carried message MUST be the `suite` of
  the Sealed Message. The carried message is authenticated by its own
  signatures, so the sender of a Retirement Notice does not have to be
  the node whose identity key is retired.

Relay List (0x05):
: a RelayList structure ({{relay-addresses}}): the relays at which the
  sender receives Sealed Messages ({{node-relays}}). `content_length`
  MUST be the size of a valid RelayList.

## Relay Addresses and Contacts {#relay-addresses}

A relay address says how to reach a relay:

~~~
struct {
  uint8  transport;
  uint16 port;
  uint8  host_length;
  opaque host[host_length];
} RelayAddress;

struct {
  uint8        count;
  RelayAddress relays[count];
} RelayList;
~~~

* `transport`: 0x01 for a stream over TCP, 0x02 for datagrams over UDP
  ({{transport}}).

* `port`: the TCP or UDP port, not 0.

* `host`: a DNS name, or an IPv4 address in dotted-decimal form, or an
  IPv6 address in the text form of {{RFC5952}}, in ASCII.
  `host_length` MUST be at least 1.

A RelayList is valid if `count` is between 1 and 16, every RelayAddress
in it has a `transport` of 0x01 or 0x02, a non-zero `port` and a
`host_length` of at least 1, and no two of them are equal. Its size is
`1 + sum(4 + host_length)` bytes, at most 4145.

### Contacts {#contacts}

A Contact is what a node gives to another node, through an
authenticated channel ({{security}}), so that the other node can send
to it:

~~~
struct {
  uint8     suite;
  opaque    node_id[32];
  RelayList relays;
} Contact;
~~~

`node_id` is the Node Identifier of one identity key of the node, of
suite `suite`, and `relays` is the relay list of that identity key
({{node-relays}}). The text form of a Contact is the ASCII string
`pqsm1:` followed by the base64url encoding, without padding
({{RFC4648}}, Section 5), of the Contact structure.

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

## Retrieval Messages (0x07 to 0x0B) {#retrieval-messages}

These messages are used to retrieve stored Sealed Messages from a
relay ({{retrieval}}).

~~~
struct { opaque node_id[32]; }               RetrieveRequestBody;
struct { opaque challenge[32]; }             ChallengeBody;
struct { opaque ik[Nik];
         RelayAddress relay;
         opaque signature[Nsig]; }           RetrieveBody;
struct { uint32 batch; uint32 count; }       RetrievalEndBody;
struct { uint32 batch; }                     RetrievalAckBody;
~~~

`body_length` MUST be 32 for a Retrieve Request and a Challenge,
`Nik + 4 + host_length + Nsig` for a Retrieve, 8 for a Retrieval End
and 4 for a Retrieval Ack. In a Retrieve, `relay` is the address of the
relay to which the node sent it, as it appears in the node's relay
list, and `signature` is
`Sign(IK_sk, retrieve_signed_data)`, with:

~~~
retrieve_signed_data = "PQSM-v1-retrieve" || 0x00 || uint8(Suite)
                       || NodeID || challenge || relay
~~~

where `NodeID` is the Node Identifier of `ik` and `challenge` is the
challenge of the Challenge that the relay sent on the same connection.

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

## Revocation (0x05) {#revocation}

A Revocation declares that an identity key is no longer valid, without
naming a replacement ({{retirement}}).

~~~
struct {
  opaque ik[Nik];
  opaque signature[Nsig];
} RevocationBody;
~~~

`body_length` MUST be `Nik + Nsig`. `ik` is the identity public key
that is revoked. `signature` is `Sign(IK_sk, revocation_signed_data)`
with:

~~~
revocation_signed_data = "PQSM-v1-revocation" || 0x00
                         || uint8(Suite) || NodeID
~~~

where `NodeID` is the Node Identifier of `ik` for `suite`.

A Revocation is valid if and only if
`Verify(ik, revocation_signed_data, signature)` succeeds.

A Revocation contains no time and no counter. It does not expire, and a
node can sign it long before it sends it ({{retiring}}).

## Rotation (0x06) {#rotation}

A Rotation declares that an identity key is no longer valid and names
the identity key that replaces it, called the successor
({{retirement}}).

~~~
struct {
  opaque ik[Nik];
  uint8  new_suite;
  opaque new_node_id[32];
  opaque signature[Nsig];
  opaque successor[body_length - Nik - 33 - Nsig];
} RotationBody;

struct {
  opaque new_ik[Nik'];
  opaque new_signature[Nsig'];
} Successor;
~~~

`body_length` MUST be at least `Nik + 33 + Nsig`.

* `ik`: the identity public key that is retired, for the suite `suite`
  of the Outer Header. `NodeID` is its Node Identifier.

* `new_suite`, `new_node_id`: the suite and the Node Identifier of the
  successor. The successor can use a different suite than the retired
  key.

* `signature`: `Sign(IK_sk, rotation_signed_data)`, with the signature
  algorithm of `suite`.

* `successor`: a Successor structure, in which `Nik'` and `Nsig'` are
  the sizes `Nik` and `Nsig` of the suite `new_suite`. `new_ik` is the
  identity public key of the successor, and `new_signature` is
  `Sign(NewIK_sk, successor_signed_data)`, with the signature algorithm
  of `new_suite`.

~~~
successor_signed_data = "PQSM-v1-successor" || 0x00
                        || uint8(new_suite) || new_node_id
                        || uint8(Suite) || NodeID

rotation_signed_data  = "PQSM-v1-rotation" || 0x00
                        || uint8(Suite) || NodeID
                        || uint8(new_suite) || new_node_id
                        || SHA256(successor)
~~~

The holder of the successor key signs first; the retired key then signs
data that includes the hash of the complete `successor` field.

A Rotation is valid if and only if:

1. `new_suite` differs from `suite`, or `new_node_id` differs from
   `NodeID`;

2. the length of `successor` is at most 16384 bytes; and

3. `Verify(ik, rotation_signed_data, signature)` succeeds for `suite`.

None of these conditions depends on `new_suite`, which can be any
value. Every party that supports `suite` therefore reaches the same
decision on the same Rotation, whichever other suites it supports.

Two Rotations for the same `NodeID` agree if they have the same
`new_suite`, `new_node_id` and `SHA256(successor)`, and conflict
otherwise.

The successor of a valid Rotation is verified by a receiver if and only
if the receiver supports `new_suite`, the length of `successor` is
`Nik' + Nsig'`, `new_node_id` is the Node Identifier of `new_ik` for
`new_suite`, and `Verify(new_ik, successor_signed_data, new_signature)`
succeeds for `new_suite`. This check does not affect the validity of
the Rotation: a valid Rotation retires `NodeID` for every receiver
({{retirement-status}}), and the check tells a receiver whether the
named successor agreed to be the successor. Without it, a node could
name the identity key of another node as its successor. A receiver that
does not support `new_suite` cannot make the check; it cannot
communicate with the successor either.

The limit of 16384 bytes bounds the size of a Rotation for a receiver
that does not support `new_suite`. A suite whose `Nik + Nsig` exceeds
this limit cannot be the suite of a successor.

# Encryption {#encryption}

The Inner Message is encrypted with HPKE in base mode ({{RFC9180}},
Section 6.1), using the single-shot API, with the KEM, KDF and AEAD of
the suite. For the KDF of this document, this is identical to base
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

Each node has one sequence counter per identity key. The `sequence` of
each Inner Message a node sends MUST be strictly greater than the
`sequence` of every Inner Message it previously sent with the same
identity key, including across restarts. A node can meet this
requirement by persisting its counter, or by deriving it from a clock
that never goes backwards. A node MUST NOT send a `sequence` greater
than 2^64 - 1; after sending the value 2^64 - 1, it cannot send again
with that identity key, and replaces it with a Rotation
({{retirement}}).

# Node State {#node-state}

For each suite that it supports, a node holds:

* its own Node Identifiers: the Node Identifiers of every identity key
  of that suite that it has or has had, if any;

* a retirement table, mapping a Node Identifier to its retirement
  status ({{retirement-status}});

* its outstanding Fetches ({{processing-bundle}}) and the Bundles that
  it holds;

* the one-time prekeys that it has encrypted a message to
  ({{sending}});

* a relay table, mapping the Node Identifier of a peer to the relay
  list that the node knows for it and to the `sequence` of the Relay
  List content that it came from, if any ({{node-relays}}).

For each of its identity keys, a node holds:

* the identity key pair, its suite and its Node Identifier;

* its signed prekeys and one-time prekeys that have not been deleted,
  with their private keys;

* its sequence counter;

* its relay list, and for each relay that it has removed from it, the
  time at which it last published prekeys there ({{node-relays}});

* a peer table, mapping a Node Identifier to a peer record containing
  the peer's identity public key and `last_sequence`, the `sequence` of
  the last Inner Message accepted from that peer by this identity key;

* the Retirement messages for this identity key that it has sent, and
  those that it has accepted, with the time at which it first sent or
  accepted one ({{retiring}}, {{processing-retirement}}).

All the identity keys of one suite thus share one retirement table:
a status that the node records applies to all of them. The node
processes a Sealed Message with the state of the identity key that the
message is addressed to ({{receiving}}, step 4), and any other message
with the state of the suite of the message. It rejects a message of a
suite that it does not support. A node that supports a suite without
having an identity key of it can thus fetch and process the Bundles and
Retirement messages of that suite, for example those of a successor
({{processing-retirement}}), but cannot send Sealed Messages in it.

A node MUST NOT delete a peer record or decrease its `last_sequence`,
including across restarts: replay protection ({{security}}) depends on
it. In the same way, a node MUST NOT delete an entry of the retirement
table or one of its own Node Identifiers, and MUST NOT change the
retirement table other than as specified in {{retirement-status}}.
The only exception is a retired identity key whose private keys have
all been deleted: the node MAY then delete the state of that identity
key, except the Retirement messages listed above. Its Node Identifier
remains one of the node's own Node Identifiers.

# Receiving a Sealed Message {#receiving}

A node processing a received byte string `M` MUST perform the following
steps, in this order. If any step says to reject, the node rejects the
message and stops.

1. If `M` is shorter than 8 bytes, or its Outer Header is not valid
   ({{header}}), reject.

2. If `type` is 0x04, process the message as a Bundle
   ({{processing-bundle}}) instead. If `type` is 0x05 or 0x06, process
   the message as a Retirement message ({{processing-retirement}})
   instead. Otherwise, if `type` is not 0x01, reject.

3. If `body_length` is less than `37 + Nenc + Nt + 45 + Nik + Nsig`,
   reject. Parse the Sealed Message.

4. If `receiver` is not the Node Identifier of one of the node's own
   identity keys of suite `suite`, reject. The following steps use the
   state of that identity key and of suite `suite` ({{node-state}}).

5. If the node holds no prekey private key of kind `prekey_kind` and
   identifier `prekey_id` for that identity key, reject.

6. Compute `info` and `aad` and decrypt the Inner Message with
   `OpenBase` ({{encryption}}). If decryption fails, reject.

7. If the plaintext is shorter than `45 + Nik + Nsig` bytes, reject.
   (After step 3 this cannot occur with the AEAD of this document;
   the check is kept for robustness.)
   Parse the Inner Message. If `content_type` is not 0x01, 0x02, 0x03,
   0x04 or 0x05, if the plaintext length is not
   `45 + Nik + content_length + Nsig`, or if `content_length` does not
   meet the constraint of `content_type`, reject.

8. If `sender` is not `SHA256("PQSM-v1-node-id" || 0x00 ||
   uint8(suite) || sender_ik)`, or `sender` is `ZERO_ID` or equal to
   `receiver`, reject.

9. If `Verify(sender_ik, message_signed_data, signature)` fails,
   reject.

10. If `sender` is retired ({{retirement-status}}), reject, unless
    `content_type` is Retirement Notice and `content` is a Retirement
    message for `sender`. If the peer table has a record for `sender`
    and `sequence` is not greater than its `last_sequence`, reject.

11. If `content_type` is Acknowledgment and `status` is not 0x00, 0x01
    or 0x02, reject. If `content_type` is Retirement Notice and
    `content` is not a Revocation or Rotation message with the same
    `suite` as `M` that the node accepts in its current state
    ({{processing-retirement}}), reject. If the peer table has no
    record for `sender` and the node's limit on the rate of creation of
    new peer records ({{security}}) is exceeded, reject.

12. Accept the message:

    * If `prekey_kind` is 0x02, delete the private key of the one-time
      prekey `prekey_id`.

    * Create the peer record for `sender` with `sender_ik`, if it does
      not exist, and set its `last_sequence` to `sequence`.

    * If `content_type` is Retirement Notice, apply the carried
      Revocation or Rotation message, as checked in step 11
      ({{processing-retirement}}).

    * Deliver `sender`, `content_type` and `content` to the
      application.

When it processes a Sealed Message, a node changes its state only in
step 12. A rejected message therefore never changes the state, and each
Inner Message is accepted at most once ({{security}}).

Since a Node Identifier is the hash of the identity public key, and
assuming that SHA-256 is collision resistant, an existing peer record
always contains the same identity public key as any later accepted
message from that peer.

# Relays and Prekey Distribution {#bundles}

## Relays of a Node {#node-relays}

Each identity key of a node has a relay list: a valid RelayList
({{relay-addresses}}) of the relays at which the node receives Sealed
Messages for that key. The node chooses these relays. A node:

* publishes the prekeys of the identity key at each relay of its relay
  list, and retrieves the Sealed Messages stored for it at each of them
  ({{retrieval}});

* publishes prekeys at a relay before it adds the relay to a relay list
  that it gives to other nodes;

* MUST continue to retrieve from a relay that it removed from its relay
  list until 30 days after it last published prekeys there, and at
  least once after that moment, since senders can hold Bundles from
  that relay until then;

* gives its relay list to other nodes in a Contact ({{contacts}}), and
  sends it to its peers in a Relay List content ({{inner}}) whenever it
  changes.

A node records in its relay table, for a Node Identifier `N`:

* the relay list of a Contact for `N` that the application gives it;

* the relay list of a Relay List content that it accepts from `N`,
  with any of its identity keys, if no Relay List content from `N` is
  recorded, or if its `sequence` is greater than that of the one
  recorded. The `sequence` numbers of `N` come from one counter
  ({{sequence}}), so the greatest is the most recent; a Relay List that
  arrives after a more recent one changes nothing;

* when it accepts a Rotation for `N` whose successor is verified
  ({{rotation}}), or verifies the successor of a Rotation later
  ({{processing-retirement}}), and has no relay list for the
  successor, the relay
  list of `N`, as the relay list of the successor, without a
  `sequence`. The owner publishes the successor's prekeys there (see
  below).

To send to `N`, a node sends its Fetch for `N` to a relay of the relay
list of `N` in its relay table, and sends each Sealed Message to the
relay that answered with the Bundle that it uses for that message. A
node that has no relay list for `N` cannot send to `N`. A node SHOULD
send all its messages to `N` through the same relay, and use another
relay of the list only when that relay does not answer: messages to
one recipient through two relays can be retrieved in another order than
they were sent, and the earlier one is then rejected ({{receiving}},
step 10). A node SHOULD send its Relay List to a peer in or before its
first messages to that peer, so that the peer can answer it.

A node that replaces an identity key with a Rotation SHOULD publish the
prekeys of the successor at the relays of the relay list of the retired
key, and keep them there until at least 30 days after the Rotation, so
that peers find the successor where they found the retired key
({{processing-retirement}}).

## Relay Behavior

A relay stores Prekey Records and Sealed Messages. Relays are
not trusted for any security property of PQSM.

On receiving a Publish message, a relay MUST compute `NodeID` from
`suite` and `ik`, MUST reject the Publish if that Node Identifier is
retired ({{relay-retirement}}), and MUST discard every Prekey Record
that is not valid for that `ik` and `NodeID`. It then stores `ik` for
that node. It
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
`not_after`, after which only the owner's rule that a `prekey_id` is
never reused ({{prekeys}}) prevents that identifier from being stored
again. A relay that stores no unexpired signed prekey for that
node does not answer. A relay answers a Fetch for a retired Node
Identifier as specified in {{relay-retirement}}, and never with a
Bundle.

A relay stores each Sealed Message for the node identified by its
`receiver` until that node retrieves it ({{retrieval}}). A relay MUST
reject a Sealed Message whose `body_length` is less than
`37 + Nenc + Nt + 45 + Nik + Nsig`, or whose `receiver` is not a Node
Identifier for which it has, in the last 30 days, accepted a Publish
with a valid signed prekey. A
relay MUST NOT modify a message. A relay does not forward messages to
other relays: a sender sends each Sealed Message to a relay of the
recipient ({{node-relays}}).

## Retrieving Stored Messages {#retrieval}

A node retrieves the Sealed Messages stored for one of its identity
keys over a stream connection to the relay:

1. The node sends a Retrieve Request with its Node Identifier.

2. The relay answers with a Challenge, whose `challenge` is 32 bytes
   from a cryptographically secure random number generator, new for
   each Challenge.

3. The node sends a Retrieve, signed with the identity key over that
   challenge and over the address at which it reached the relay.

4. The relay MUST reject the Retrieve, and close the connection, unless:
   the last Challenge that the relay sent on this connection was sent
   less than 60 seconds before, and no earlier Retrieve used it; the
   Node Identifier of `ik` for `suite` is that of the Retrieve Request
   that this Challenge answered; `relay` is equal, byte for byte, to one
   of the relay's own addresses, which are the RelayAddress values under
   which it is listed in relay lists; the Node Identifier is not revoked
   ({{relay-retirement}}); and `Verify(ik, retrieve_signed_data,
   signature)` succeeds.

5. Otherwise the relay sends the Sealed Messages that it stores for
   that Node Identifier, in the order in which it received them, and
   then a Retrieval End whose `count` is their number and whose `batch`
   is 0. These messages form batch 0 of the connection.

6. After it has processed them ({{receiving}}), the node sends a
   Retrieval Ack whose `batch` is that of the Retrieval End. The relay
   then deletes the messages of that batch. A relay that receives no
   Retrieval Ack for a batch keeps its messages, and sends them again
   at the next retrieval, on a new connection.

On the same connection, the relay MAY then send Sealed Messages that
arrive later, as further batches, numbered 1, 2 and so on, each followed
by its Retrieval End. A batch contains only messages that the relay has
not yet sent on this connection, and the relay sends a batch only after
it has received the Retrieval Ack of the previous one. A connection is
used for one retrieval: a relay ignores a Retrieve Request on a
connection on which a Retrieve has been accepted. The relay deletes the
messages of a batch when it receives a Retrieval Ack with that batch
number, and ignores a Retrieval Ack whose `batch` names no batch of the
connection, or one that it has already deleted.

A node SHOULD NOT send the Retrieval Ack of a batch in which it
rejected a message only because its limit on the creation of new peer
records was exceeded ({{receiving}}, step 11); it retrieves the batch
again later, when the messages that it accepted are rejected as
replays and the others can be accepted. It closes the connection, so
that the relay sends it no later batch before the messages of this
one, and retrieves again on a new connection.

A node SHOULD retrieve from each of its relays at least once a day. A
message encrypted to a one-time prekey of a key that is not retired just
before the prekey's `not_after` can then still be decrypted, since the
node keeps the private key for two days after `not_after` ({{prekeys}}).

Because the signature covers the relay's address, a relay cannot use a
Retrieve that it receives to retrieve the node's messages from another
relay. A Sealed Message that a node receives twice is rejected the
second time ({{receiving}}), so sending a batch again after a lost
Retrieval Ack is safe. A relay MAY delete stored Sealed Messages that
nobody retrieves, under its storage limits ({{security}}).

The owner rules of {{retiring}} do not forbid signing a Retrieve: a
node can retrieve the messages addressed to a rotated identity for as
long as it holds its identity private key.

## Retirement Messages at a Relay {#relay-retirement}

A relay records a retirement status ({{retirement-status}}) for Node
Identifiers, and stores the Retirement messages that justify it.

On receiving a Revocation or Rotation message, from any party, a relay
MUST reject it if it is not valid ({{revocation}}, {{rotation}}) or if
it does not change the status of its Node Identifier `N`
({{retirement-status}}). Otherwise the relay records the new status of
`N`, stores the message, and deletes every Prekey Record it stores for
`N`. A relay then stores for `N`:

* the Revocation, if `N` was revoked by a Revocation; the relay MAY
  then delete the Rotations it stored for `N`;

* the Rotation, if `N` is rotated;

* both Rotations, if `N` was revoked by two Rotations that conflict
  ({{rotation}}). A Revocation that the relay receives afterwards does
  not change the status of `N`, and is rejected.

A relay does not check whether the successor of a Rotation is verified
({{rotation}}): this is for each node to do.

A relay answers a Fetch for a retired Node Identifier with the
Revocation, if it stores one for it, and otherwise with the Rotation or
the two Rotations that it stores for it. A node that these messages
concern ({{processing-retirement}}) and that has no status for the Node
Identifier thereby reaches the status that the relay recorded; a node
that already has a status for it reaches that status or revoked.

A relay MUST NOT change a retirement status other than as specified in
{{retirement-status}}, and SHOULD NOT delete one: a relay that deletes
the status of a revoked Node Identifier can again be made to distribute
prekeys signed with the exposed key.

A relay continues to store Sealed Messages addressed to a rotated Node
Identifier, which its owner can still retrieve and receive
({{retiring}}). A relay SHOULD NOT store or hand out Sealed Messages
addressed to a revoked Node Identifier, and SHOULD delete those it
stores: the prekey private
keys of a revoked identity may be in the hands of an attacker.

## Processing a Bundle {#processing-bundle}

A Bundle answers the Fetch for Node Identifier
`N = SHA256("PQSM-v1-node-id" || 0x00 || uint8(suite) || ik)` and suite
`suite`, where `suite` and `ik` are those of the Bundle. A Fetch is
outstanding from when the node sends it until a Bundle answering it is
accepted, or a Retirement message for `N` is accepted
({{processing-retirement}}); a rejected message does not change this.
A node can have several Fetches for `N` outstanding, for example to
obtain several one-time prekeys. Each accepted Bundle for `N` ends
exactly one of them, and an accepted Retirement message for `N` ends
all of them.
A relay does not answer every Fetch, so a node SHOULD consider a Fetch
no longer outstanding after a local timeout.

A node MUST reject a Bundle unless it answers an outstanding Fetch, `N`
is not retired ({{retirement-status}}), its
signed prekey is a valid Prekey Record of kind 0x01, and its one-time
prekey, if present, is a valid Prekey Record of kind 0x02
({{prekeys}}).

## Sending a Sealed Message {#sending}

To send content to node `N`, a sender:

1. obtains a Bundle for `N` that it accepted ({{processing-bundle}})
   and whose signed prekey's `not_after` is greater than now;

2. selects the one-time prekey of the Bundle if there is one, its
   `not_after` is greater than now, and the sender has not already
   encrypted a message to it; and the signed prekey otherwise;

3. increments its sequence counter, builds the Inner Message and
   encrypts it ({{encryption}}).

A sender MUST NOT send a Sealed Message to a Node Identifier that is
retired ({{retirement-status}}).

A sender MUST NOT encrypt two messages to the same one-time prekey. To
this end, a sender remembers, for each one-time prekey it has encrypted
a message to, the suite, the recipient's Node Identifier and the
`prekey_id`; it MAY forget an entry after the prekey's `not_after`. A
sender MAY reuse the signed prekey of a Bundle for several messages
until its `not_after`.

# Retiring an Identity Key {#retirement}

A node retires an identity key when it stops using it. There are two
Retirement messages:

* A Revocation ({{revocation}}) declares that the identity key is no
  longer valid, and names no replacement. It is the message to sign
  when the private key may have been exposed, and the message to have
  ready for when it is lost.

* A Rotation ({{rotation}}) declares that the identity key is no longer
  valid, and names the identity key that replaces it. It is the message
  to sign for a planned replacement, when the node has no reason to
  believe that the private key has been exposed. A node SHOULD perform
  such a replacement at least every 90 days ({{security}}).

Both are signed with the retired key, can be verified by any party, and
are not addressed to a recipient: any party can store and forward them.

## Retirement Status {#retirement-status}

Nodes and relays record a retirement status for Node Identifiers, in
one retirement table for each suite that they support ({{node-state}}).
A Node Identifier with no recorded status is active.
Otherwise it is retired, and its status is one of:

rotated:
: One Rotation was accepted for it. The status includes the
  `new_suite`, `new_node_id` and `SHA256(successor)` of that Rotation.

revoked:
: A Revocation was accepted for it, or two Rotations that conflict
  ({{rotation}}).

A valid Retirement message for a Node Identifier `N` changes the status
of `N` as shown in {{status-table}}. In every other case it does not
change the status of `N`.

| Message | Status of N | New status of N |
|---------|-------------|-----------------|
| Revocation | active | revoked |
| Revocation | rotated | revoked |
| Rotation | active | rotated, by this Rotation |
| Rotation | rotated, by a Rotation that conflicts with it | revoked |
{: #status-table title="Changes of Retirement Status"}

A status therefore never goes back: a retired Node Identifier never
becomes active again, and a revoked Node Identifier stays revoked. The
status that results from a set of valid Retirement messages for `N`
does not depend on the order in which they are processed, nor on the
suites that the party supports other than that of `N`.

Two Rotations that conflict, both signed with the same key, show that
this key is used by more than one party, or by a faulty one; `N` is
then revoked. A Revocation also applies after a Rotation.
In both cases, the successor named by the earlier Rotation is no longer
vouched for by `N`; it remains a node of its own, with the status
recorded for its own Node Identifier.

## Retiring One's Own Identity Key {#retiring}

To retire an identity key, a node sends a Revocation or a Rotation to
the relays to which it published prekeys of that identity (see
{{security}} for an exception for a Rotation), and SHOULD
send it to its peers in Retirement Notices ({{inner}}). A Retirement
Notice for a key can be sent with that key itself, as its last
messages, or with any other identity key of the same suite, such as a
successor that uses the same suite. A successor that uses another suite
cannot send it, since a Sealed Message has a single suite. For a
Rotation, the node also needs the signature of the successor key
({{rotation}}), and SHOULD publish prekeys of the successor before it
sends the Rotation.

Before a node sends a Retirement message for its own identity key to
any party, it applies the message to the state of the suite of that
key: if the message changes the status of the key's Node Identifier
({{retirement-status}}), the node records the new status, considers
every Fetch for that Node Identifier no longer outstanding, and
discards every Bundle of it that it holds. It does so for each
Retirement message that it sends, and keeps a copy of each.

A peer that has recorded a Node Identifier as retired rejects every
later Sealed Message from it, except a Retirement Notice that carries
a Retirement message for that same Node Identifier ({{receiving}},
step 10). A node can therefore deliver every Retirement message for a
key in Retirement Notices signed with that key, as long as it holds the
key and the peer accepts its `sequence`. An attacker who holds a copy
of the key can make a peer accept a `sequence` that the node cannot
exceed; such a peer still obtains the message from a relay, with a
Fetch.

A node MUST NOT sign a Rotation for an identity key when it has reason
to believe that the private key has been exposed: an attacker who holds
the key can sign a Rotation that names a successor of its own
({{security}}). The node uses a Revocation instead, and distributes
its new Node Identifier
in the same way as it distributed the first one.

From the moment it sends a Retirement message for an identity key to
any party, or accepts one for it that it did not send
({{processing-retirement}}), a node:

* MUST NOT sign with that key any Prekey Record, any Rotation, any
  `successor_signed_data`, or any Inner Message other than a Retirement
  Notice that carries a Retirement message for that key;

* MUST NOT send a Rotation for that key other than the first Rotation
  that it signed and sent for it, and MUST NOT send that one after it
  has sent or accepted a Revocation for the key. In particular, it
  never sends a Rotation for that key that it did not sign itself. To
  send its Rotation again, the node sends the copy that it kept: a new
  signature of the successor, or any change of the named successor,
  gives a Rotation that conflicts with the first;

* MUST NOT publish prekeys of that identity;

* SHOULD delete the identity private key as soon as it has sent its
  Retirement Notices and, after a Rotation, has retrieved once from
  each relay of its relay list after that moment
  ({{retrieval}}), and MUST delete it no later than 30 days after that
  moment;

* MUST delete every prekey private key of that identity no later than
  30 days after that moment.

After a Rotation, the node continues to process the Sealed Messages
addressed to the retired identity for as long as it holds prekey
private keys of that identity. It cannot acknowledge them, since the
retired key signs no Acknowledgment ({{exchanges}}). The successor is a
separate identity: it has its own Node Identifier, prekeys, sequence
counter and peer table. When both use the same suite, they share the
retirement table ({{node-state}}).

After a Revocation, the node SHOULD delete every private key of that
identity at once, including its prekey private keys; it MAY keep the
identity private key until it has sent its Retirement Notices.

A node SHOULD sign a Revocation when it generates an identity key pair,
and store it apart from the private key, without sending it. It can
then revoke the key after it has lost the private key, and it can
revoke a key that it has already replaced with a Rotation, if it learns
later that the key had been exposed. Any party that holds this
Revocation can revoke the identity, so it has to be stored where other
parties cannot read it.

A node whose prekey private keys may have been exposed, while its
identity private key was not, SHOULD perform a Rotation. PQSM has no
message to withdraw individual prekeys; a Rotation makes relays delete
all the prekeys of the retired identity, and makes senders stop using
them.

## Processing a Retirement Message {#processing-retirement}

A node receives a Retirement message either as a message of type 0x05
or 0x06, for example in answer to a Fetch, or as the content of a
Retirement Notice. In both cases, let `N` be the Node Identifier of
`ik` for the `suite` of the Retirement message.

A node MUST reject a Retirement message unless all of the following
hold:

1. The message is valid ({{revocation}}, {{rotation}}).

2. The message concerns the node, which is the case if any of the
   following holds:

   * the node has a peer record for `N` in the peer table of one of its
     identity keys of that suite, a retirement status for `N`, an
     outstanding Fetch for `N`, or a Bundle of `N` that it has not
     discarded;

   * `N` is one of its own Node Identifiers ({{node-state}});

   * the message is the content of a Retirement Notice whose `sender`
     is `N`.

3. The message changes the status of `N` ({{retirement-status}}).

Rule 2 prevents an attacker from making a node store a status for an
unlimited number of identities that it never dealt with. In its last
case, the node creates a peer record for `N` in the same step, which is
subject to the limit of step 11 of {{receiving}}.

When it accepts a Retirement message, a node:

* records the new status of `N`;

* considers every Fetch for `N` no longer outstanding, and discards
  every Bundle and Prekey Record of `N` that it holds;

* informs the application of `N` and of its new status. If the status
  is rotated, this includes `new_suite` and `new_node_id`, and whether
  the successor is verified ({{rotation}}).

An application MUST NOT treat `new_node_id` as the successor of `N`
unless the successor is verified. A node that did not support
`new_suite` when it accepted a Rotation MAY verify the successor later,
from a copy that it stored, or from a Rotation that agrees with the
recorded status and that it receives and rejects under rule 3. This
changes no state other than the relay table ({{node-relays}}): if the
successor is then verified, the node informs the application and, if
it has no relay list for the successor, records that of `N` for it.

From then on, the node rejects every Sealed Message whose `sender` is
`N`, except a Retirement Notice that carries a Retirement message for
`N` ({{receiving}}, step 10), and every Bundle for `N`
({{processing-bundle}}), and sends no Sealed Message to `N`.

A node MUST NOT send a Fetch for a revoked Node Identifier: this status
is final, and no answer to such a Fetch could be accepted. A node can
send a Fetch for a rotated Node Identifier, to learn whether it has
been revoked since. An application that relies on the successor of `N`
SHOULD do so before it gives the successor the trust of `N`.

A node MAY store the Retirement messages it accepts, and forward them
to other nodes in Retirement Notices. For a Retirement message for one
of its own Node Identifiers, this is limited by {{retiring}}: the node
can forward a Revocation, but no Rotation that it did not sign.

A node can send a Fetch for one of its own Node Identifiers, and thereby
learn whether a relay holds a Retirement message for it. A node applies
the Retirement messages that it sends itself to its retirement table
before it sends them ({{retiring}}), so a Retirement message for one of
its own Node Identifiers that it accepts under the rules above was not
sent by the node. A node that accepts such a message MUST treat the
private key of that identity key as exposed, and stops using that key as
specified in {{retiring}}, even if it has already deleted the key or the
rest of its state. If the message is a Revocation, the identity is
revoked and nothing more is needed; the node MAY forward the Revocation.
If the message is a Rotation, the succession that another party signed
has to be cancelled at the parties that received it:

* if the node can still sign a Revocation, or holds one signed in
  advance, it SHOULD send it;

* otherwise, if the node has sent a Rotation of its own, it SHOULD
  send the copy that it kept again: to relays as a message of type
  0x06, and to its peers in Retirement Notices, signed with that key
  if it still holds it or with another of its identity keys of the
  same suite. The two
  Rotations conflict, so every party that received the other one then
  records the identity as revoked ({{retirement-status}}). The node
  does not send the Rotation that it accepted: this would deliver the
  succession that it wants to cancel to parties that do not have it.

A node that can do neither has no means to cancel that succession,
which is why a node signs a Revocation in advance ({{retiring}}).

A node records no status for a successor that it has not dealt with
(rule 2), so the Retirement messages of the successor itself do not
reach it in this way. Before an application treats `new_node_id` as the
successor of `N`, the node SHOULD send a Fetch for it: a relay that
holds a Retirement message for the successor answers with it, and the
node then accepts it.

PQSM does not redirect messages from a rotated Node Identifier to its
successor: the application decides whether it sends to the successor,
which is a new recipient with its own Bundles. An implementation that
follows successors automatically MUST limit the number of Rotations it
follows for one message, since a faulty node can sign Rotations that
form a cycle.

# Message Exchanges {#exchanges}

* A node SHOULD answer a Data Request with a Data message whose
  `data_id` is the requested identifier, or with an Acknowledgment with
  status Not Found.

* A node MAY answer an accepted Data message with an Acknowledgment.
  Nodes MUST NOT acknowledge an Acknowledgment, a Retirement Notice or
  a Relay List, and MUST NOT send any response to a rejected message.

* To answer, a node obtains a Bundle of the sender at a relay of the
  sender's relay list ({{node-relays}}), using the Node Identifier of
  the accepted Inner Message, and answers with the
  identity key that accepted the message; no other identity key of the
  node answers for it.

* A retired identity sends no answer ({{retiring}}). A sender that
  expects an Acknowledgment from a Node Identifier that turns out to be
  rotated resends the content to the successor, if the application
  accepts the successor.

# Transport {#transport}

Over a stream transport such as TCP, each PQSM message is preceded by
its length as a `uint32`. Over a datagram transport such as UDP, each
datagram carries exactly one PQSM message; a message that does not fit
in one datagram MUST be sent over a stream transport.

A relay MUST reject a Fetch, a Retrieve Request or a Retrieve that it
receives over a datagram transport that does not verify source
addresses, such as UDP. Retrieval uses a stream transport
({{retrieval}}). A Fetch is 40 bytes, and its answer is a Bundle of 1334
to 11197 bytes or Retirement messages of up to 43564 bytes, so a relay
that answered Fetches from unverified addresses could be used to send
amplified traffic to a third party ({{security}}). A Fetch, a Retrieve
Request and a Retrieve are the only PQSM messages whose answer goes back
to the address they came from; an answer to a Sealed Message
({{exchanges}}) is a Sealed Message sent through a relay of the sender.
The other messages can therefore be sent in datagrams.

PQSM messages are large: a Sealed Message is at least 1322 bytes for
suite 0x01 and 6583 bytes for suite 0x02. A datagram that exceeds the
path MTU depends on IP fragmentation, which is less reliable than a
stream transport.

A sender that uses more than one transport for the same recipient can
have its messages arrive in another order than it sent them, and the
message that arrives late is then rejected ({{security}}). A sender
SHOULD use one transport for all its messages to a recipient; if some
of these messages do not fit in a datagram, that transport is a stream
transport.

Implementations MUST accept messages with a `body_length` up to 65535
bytes, and MAY accept larger ones. A node SHOULD split its one-time
prekeys over several Publish messages so that each `body_length` is at
most 65535. Relays do not exchange messages with each other: a sender
reaches the relays of a recipient through the relay list of that
recipient ({{node-relays}}).

# Security Considerations {#security}

The properties below assume that the HPKE construction of each suite is
IND-CCA2 secure, which {{I-D.ietf-hpke-pq}} argues holds as long as
either the post-quantum or the traditional component of the KEM is
secure; that the signature scheme is existentially unforgeable under
chosen-message attack (for suite 0x02, as long as either component is;
strong unforgeability is not needed, and the composite is not strongly
unforgeable once one component is broken); and that SHA-256 is collision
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
  when the message is accepted, or two days after the prekey expires
  if the message never arrives, at most 31 days after it was
  generated; for
  signed prekeys, at the latest 30 days after the prekey is replaced or
  expires. Messages encrypted to a
  signed prekey therefore have weaker forward secrecy, and nodes SHOULD
  publish enough one-time prekeys to cover their expected traffic.

Authentication:
: A node accepts an Inner Message with sender `S` only if it carries a
  valid signature under the identity key whose hash is `S`. The
  signature covers the recipient's Node Identifier and the encapsulated
  key, which prevents its reuse in another Sealed Message. Prekeys are
  signed, so a relay cannot substitute its own prekey. With suite
  0x02, authentication also resists quantum-capable attackers, as
  long as ML-DSA is secure.

Replay protection:
: A node accepts an Inner Message only if its signed `sequence` is
  greater than that of every Inner Message previously accepted from the
  same sender by the same identity key; since the signature covers the
  `receiver`, a message cannot be replayed to another identity key. A
  replayed Sealed Message is therefore rejected, and a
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

Retirement:
: A node or relay records a Node Identifier as retired only after it has
  verified a Revocation or Rotation signed with the identity key of that
  Node Identifier. From then on, a node accepts from that Node
  Identifier no Sealed Message other than a Retirement Notice about it,
  which can only make it revoked, and no Bundle for it, and a relay
  hands out none of its prekeys, including prekeys that an attacker
  signs with the exposed key afterwards. A status never goes back, so
  replaying an old Bundle, Publish or Retirement message cannot make a
  retired identity active again.

The first message accepted from a peer is trusted on first use: PQSM
binds a Node Identifier to an identity key, but not to any real-world
identity. Applications that need such a binding MUST distribute Node
Identifiers through an authenticated channel.

Recovery from compromise:
: PQSM has no continuous key update, so a compromise is not repaired by
  the next message, as it is in session protocols such as MLS
  {{RFC9420}}. It is repaired when keys are replaced.

  An attacker who obtains prekey private keys can decrypt the messages
  encrypted to those prekeys, and no others. Prekeys that the node
  generates afterwards are not affected. If the identity private key
  was not exposed, confidentiality is therefore restored without any
  action, once the exposed prekeys have expired: until then, a sender
  can still be given an exposed prekey and encrypt to it.

  An attacker who obtains an identity private key can impersonate the
  node, and publish prekeys of its own for it, to each peer and relay
  until that party learns that the key is retired ({{retirement}}). A
  Rotation ends this: at every party that has accepted the Rotation, a
  copy of the retired key can no longer be used to send messages as the
  node or to publish prekeys for it. It can still be used to make the
  identity revoked. A node SHOULD therefore replace
  its identity key with a Rotation at least every 90 days, even when it
  has no sign that the key was exposed; this interval bounds the time
  during which a key that was copied without the node noticing remains
  useful. An attacker who uses a copy of the key to sign a Rotation of
  its own causes two Rotations that conflict to exist. Every relay that
  receives both, and every node that receives both and that the
  identity concerns ({{processing-retirement}}), records the identity
  as revoked, which reveals the compromise.

  This recovery is coarser than that of a session protocol: it happens
  at each Rotation and not at each message, it reaches only the parties
  that receive the Rotation, and it changes the Node Identifier.
  Applications that need recovery at each message should use a session
  protocol.

Non-repudiation:
: A sender signs each Inner Message with its identity key. A recipient
  can show the Sealed Message, the decrypted Inner Message and the
  encapsulated key to a third party, who can then verify that the
  holder of the identity key sent that content to that recipient. PQSM
  messages are not deniable. Applications that need deniability should
  not use PQSM for those messages.

Retirement is not global. PQSM cannot make sure that every node and
relay learns that a key is retired: a relay can withhold a Retirement
message, and a node that has not received it continues to accept
messages signed with the key and to encrypt to prekeys signed with it.
A node that retires a key SHOULD therefore send the Retirement message
to every relay it uses, and to its peers directly. A node that learns
that a peer's key is revoked cannot tell which of the messages it
accepted earlier from that peer were sent by an attacker; this is for
the application to assess.

A Revocation proves only that its signer held the identity private key,
or obtained a Revocation signed in advance. An attacker in this position
can revoke the identity. This denies service to the node but exposes
nothing, and a key that an attacker holds must not be used anyway.

A Rotation is only as trustworthy as the key that signed it was at that
time. An attacker who holds an identity private key can sign a Rotation
to a successor of its own, and thereby take over what peers associate
with the identity. Three rules limit this: a node does not sign a
Rotation for a key that may be exposed, it deletes the private key
after a Rotation, and two Rotations that conflict, or a later
Revocation, make the identity revoked ({{retirement-status}}).
Applications that bind Node Identifiers to real-world identities SHOULD
confirm a successor through the same authenticated channel before they
give it the trust of its predecessor.

Every party records a Rotation on the signature of the retired key
alone, so that all parties reach the same status from the same
messages, whichever suites they support. Whether the named successor
agreed is a separate check, which only a party that supports the suite
of the successor can make ({{rotation}}). The holder of an identity key
can thus name, as its successor, a Node Identifier whose holder did not
agree; a node then reports the successor as not verified, and the
application does not treat it as the successor
({{processing-retirement}}).

A Rotation that is sent to relays links the retired Node Identifier and
its successor for every party that fetches it. A node that does not
want this link to be public can, as an exception to the
recommendation above to send the Retirement message to every relay,
send the Rotation only to its peers, in Retirement Notices, and let the
prekeys of the retired identity expire at the relays, which takes at
most 30 days.

A relay can drop, delay or reorder messages, and can withhold one-time
prekeys so that senders fall back to the signed prekey. It cannot make
a node accept a modified or replayed message. A relay that hands out
the same one-time prekey twice only causes one of the two messages to
be rejected, since the recipient deletes the private key after
accepting the other.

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
{{receiving}}). The retirement table does not add to this: a node
records a status only for one of its own Node Identifiers, for a Node
Identifier that it already deals with, or for the sender of a
Retirement Notice, for which it creates a peer record under the same
limit ({{processing-retirement}}).

A relay does not answer a Fetch, a Retrieve Request or a Retrieve
received from an unverified address ({{transport}}), so it cannot be
used to reflect and amplify traffic towards the address of a third
party.

A relay list is authenticated: it reaches a peer in a Contact through
an authenticated channel, or in a signed Relay List content. A relay
cannot change it. A peer can give a relay list that names the address
of a third party, and thereby make a node send its Fetches and Sealed
Messages for that peer there; the traffic is limited to what the node
sends to that peer, and Fetches use a stream transport or a datagram
transport that verifies source addresses. A node SHOULD limit the rate
at which it sends to the relays of one peer.

Retrieval is authenticated by a signature of the identity key over a
challenge of the relay and over the relay's address
({{retrieval}}), so no other party can retrieve, and thereby suppress,
a node's messages, and a relay cannot reuse a node's Retrieve at
another relay. A relay that does not hand out stored messages, or
deletes them, only denies service, as any relay can. A relay learns
when a node retrieves its messages, and from which network address.

A relay accepts Publish messages, Retirement messages and Sealed
Messages from any party, and any party can create identities. Relays
SHOULD limit the storage and the rate they grant to each network source
and to each Node Identifier. A relay that deletes Prekey Records or
Sealed Messages under such a limit only reduces availability; it
SHOULD NOT delete retirement statuses for this purpose
({{relay-retirement}}).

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

# IANA Considerations {#iana}

IANA is requested to create a new registry group "Post-Quantum Sealed
Messaging (PQSM)" with the following registries, all using the
"Specification Required" policy {{RFC8126}}.

PQSM Message Types:
: Initial contents in {{type-table}}. Values 0x00 and 0xFF are reserved.

PQSM Suites:
: Initial contents in {{suite-table}} and {{size-table}}. Value 0x00 is
  reserved. The sum `Nik + Nsig` of a suite MUST NOT exceed 16384
  ({{rotation}}). The specification of a new suite MUST define its
  `Sign` and `Verify` functions ({{signatures}}) and the check that a
  prekey public key is valid for its KEM ({{prekey-records}}).

PQSM Content Types:
: 0x01 Data, 0x02 Acknowledgment, 0x03 Data Request, 0x04 Retirement
  Notice, 0x05 Relay List. Value 0x00 is reserved.

--- back

# Implementation Status
{:removeinrfc="true"}

This section records the status of known implementations of the
protocol defined by this specification at the time of posting of this
Internet-Draft, as described in {{RFC7942}}.

The repository of this document contains:

* A proof-of-concept implementation in C++, which uses BoringSSL for
  all cryptographic operations. It implements both suites, nodes and
  relays, every message of this document, the stream and datagram
  transports over TCP and UDP, relay lists, Contacts and retrieval. It
  includes a node daemon and a relay daemon, keeps their state on disk
  encrypted, runs the timed rules of this document (prekey
  replacement and deletion, Rotation, retirement deadlines), and is
  tested end to end, under sanitizers and by fuzzing. It also produces
  test vectors for both suites. It has not had an independent security
  audit.

* A model of this document in the Lean 4 proof assistant, with
  machine-checked proofs of properties of the message formats and of
  the processing rules: unique parsing, rejection without change of
  state, replay protection, single use of one-time prekeys, prekey
  deletion deadlines, the retirement rules (including that parties
  that process the same Retirement messages reach the same status),
  the rules for a node's own identity keys, relay behaviour, relay
  lists, authenticated retrieval with deletion only after
  acknowledgement, end-to-end delivery through a relay, and the
  transport rules. The cryptographic algorithms are abstract in this
  model, which therefore says nothing about their security.

* A model of the cryptographic core in CryptoVerif, with computational
  proofs, under the assumptions above, of: the confidentiality of the
  content and of the sender's identity, including forward secrecy for
  one-time prekeys; the authentication of Inner Messages, Prekey
  Records, Rotations, successors, Revocations and Retrieves, with every
  signature context made by the same key; and the separation of these
  contexts. It does not model time, state or the relay rules, which the
  Lean model covers.
