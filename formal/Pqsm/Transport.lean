/-
  Transport (spec "Transport"): stream framing and datagrams.

  "Over a stream transport such as TCP, each PQSM message is preceded by its
  length as a `uint32`. Over a datagram transport such as UDP, each datagram
  carries exactly one PQSM message; a message that does not fit in one
  datagram MUST be sent over a stream transport."

  The relay rule of the same section (a Fetch received over a datagram
  transport that does not verify source addresses is rejected) is `relayRecv`
  in `Pqsm/Relay.lean`.
-/
import Pqsm.Relay

namespace Pqsm

/-- One framed message: its length as a `uint32`, then the message. -/
def frameCodec : Codec Bytes :=
  Codec.iso (Codec.seq (Codec.uint 4) fun n => Codec.bytes n) (fun p => p.2)
    (fun x => (x.length, x))
    (by rintro ⟨n, x⟩ ⟨-, h⟩; simp only [Codec.bytes] at h; simp [h])

/-- What is written on a stream for a sequence of messages: each one framed
    (`frameCodec.enc M` is `uint32(len(M)) || M`). -/
def encodeStream : List Bytes → Bytes
  | [] => []
  | M :: Ms => frameCodec.enc M ++ encodeStream Ms

/-- Split a byte string into at most `fuel` framed messages. -/
def unframe : Nat → Bytes → Option (List Bytes)
  | 0, b => if b = [] then some [] else none
  | fuel + 1, b =>
    if b = [] then some [] else
    match frameCodec.dec b with
    | some (M, r) => (unframe fuel r).map (M :: ·)
    | none => none

/-- Split a complete byte string received on a stream into its messages
    (every frame takes at least four bytes, so `b.length` frames are enough). -/
def decodeStream (b : Bytes) : Option (List Bytes) := unframe b.length b

/-- A datagram carries exactly one PQSM message, with no framing: the datagram
    is decoded as a message, and `decodeMessage` allows no trailing bytes. -/
def decodeDatagram (sup : Suite → Bool) (D : Bytes) : Option PqsmMessage := decodeMessage sup D

/-- The transport an honest sender uses for `M` when datagrams of at most
    `maxDatagram` bytes can be sent: "a message that does not fit in one
    datagram MUST be sent over a stream transport". `verified` says whether
    the datagram transport verifies source addresses. -/
def sendVia (maxDatagram : Nat) (verified : Bool) (M : Bytes) : Transport :=
  if M.length ≤ maxDatagram then .datagram verified else .stream

end Pqsm
