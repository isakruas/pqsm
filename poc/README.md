# PQSM implementation (C++20, BoringSSL)

An implementation of `draft-ruas-pqsm`, Post-Quantum Sealed Messaging
(the specification is `../draft-ruas-pqsm.md`). It consists of:

* `pqsm-node`: a node daemon and its command line. It keeps the node's
  identity keys and prekeys, publishes prekeys at relays, sends and
  receives Sealed Messages, acknowledges and resends, replaces its signed
  prekey and rotates its identity keys on schedule, and handles Revocations
  and Rotations, including the automatic response when one of its own keys
  is found exposed.
* `pqsm-relay`: a relay daemon over TCP and UDP, with durable storage,
  limits per network source and per Node Identifier, and the retrieval of
  stored messages of the specification (messages 0x07 to 0x0B).
* `libpqsm`: the library both are built on (`include/pqsm/`, `src/`).

All cryptography comes from BoringSSL, pinned to commit
`e03ce00244c9e38f60a52245d3c8a4e4669780ea`: HPKE with X-Wing (KEM `0x647A`,
MLKEM768-X25519), HKDF-SHA256 and ChaCha20-Poly1305, Ed25519, ML-DSA-65,
SHA-256, scrypt and XChaCha20-Poly1305 for the encryption of state at
rest, and the random number generator. The implementation contains no
cryptographic algorithm of its own.

This implementation has not had an independent security audit. Read
"Security notes" before relying on it.

Contents: [Build and install](#build-and-install) ·
[Quick start](#quick-start) · [Configuration of pqsm-node](#configuration-of-pqsm-node) ·
[Configuration of pqsm-relay](#configuration-of-pqsm-relay) ·
[Command reference](#command-reference) · [What the node does](#what-the-node-does) ·
[On-disk format](#on-disk-format) ·
[Security notes](#security-notes) · [Conformance](#conformance-musts-and-shoulds) ·
[Library and tests](#library-and-tests) · [Test vectors](#test-vectors) ·
[License](#license)

## Build and install

### Downloading the programs

Every release (a tag `v*`) has archives of `pqsm-node` and `pqsm-relay`
with the example configurations and the license files (`LICENSE`,
`NOTICE`, `licenses/BoringSSL-LICENSE`), built and tested by the workflow
`.github/workflows/poc.yml`, and a `SHA256SUMS` file:

| System | Archives | Notes |
|--------|----------|-------|
| Linux | `pqsm-linux-x86_64`, `-aarch64`, `-i386`, `-armv7`, `-armv6`, `-riscv64` (`.tar.gz`) | Static (musl): no dependency, any distribution. |
| macOS | `pqsm-macos-arm64`, `-x86_64` (`.tar.gz`) | macOS 12 or later. |
| Windows | `pqsm-windows-x86_64`, `-arm64` (`.zip`) | Static `.exe` files; Windows 10 version 1903 or later. |

These are the architectures that BoringSSL supports (little-endian only:
not s390x or ppc64le). Unpack the archive and run the programs from where
they are, or copy them to a directory of the `PATH`.

### Building

The reference build runs inside the Docker image of this directory (Debian
trixie, clang 19, g++ 14, BoringSSL built at the commit in
`BORINGSSL_COMMIT`). Docker is rootless here: do not pass `--user`.

```sh
./run.sh                    # builds the image, then:
                            #  g++ and clang++ builds (-Wall -Wextra -Wpedantic -Werror) + ctest
                            #  clang++ -fsanitize=address,undefined build + ctest
                            #  libFuzzer run (FUZZ_SECONDS, default 120)
FUZZ_SECONDS=0 ./run.sh     # without fuzzing
```

The binaries are then in `build/g++/` and `build/clang++/`. To build and
install by hand, inside the image:

```sh
docker build -t pqsm-poc .
docker run --rm -v "$PWD":/src -w /src pqsm-poc sh -c \
  'cmake -S . -B build/rel -G Ninja -DCMAKE_BUILD_TYPE=Release -DCMAKE_INSTALL_PREFIX=/src/dist &&
   ninja -C build/rel && ctest --test-dir build/rel && cmake --install build/rel'
```

This installs `dist/bin/pqsm-node`, `dist/bin/pqsm-relay` and the example
configurations in `dist/share/pqsm/examples/`. The programs are linked
statically against BoringSSL and need only the C++ runtime. Outside the
image, build BoringSSL at the pinned commit and set `BORINGSSL_ROOT` (its
install prefix: `include/`, `lib/libcrypto.a`) and `BORINGSSL_SRC` (its
source tree), as the `Dockerfile` does.

Without Docker, `ci/build-native.sh WORK_DIR` fetches BoringSSL at the
pinned commit, builds it and this directory (Release, -Werror) and runs
every test; the programs end up in `WORK_DIR/pqsm/`. It needs git, CMake
3.25, Ninja and a C++20 compiler (macOS: Xcode's clang; Windows: llvm-mingw
and NASM, in the shell of Git for Windows, with `CC=clang CXX=clang++`).
`ci/build-linux-static.sh PLATFORM WORK_DIR` does the same in an Alpine
container with `-DPQSM_STATIC=ON`, for the static Linux programs. The
workflow uses these scripts; `ci/package.sh` makes the release directories.

### Operating systems

Everything the programs need from the system is in one layer,
`include/pqsm/os.hpp`, implemented by `src/os_posix.cpp` (Linux, macOS)
and `src/os_windows.cpp` (Windows 10 version 1803 or later):

| | POSIX | Windows |
|-|-------|---------|
| Private files and directories | owner and mode 0600 / 0700 | owner and a protected access control list granting access to the user, SYSTEM and Administrators only |
| Lock of a state directory | `flock` | `LockFileEx` |
| Durable replacement | `fsync`, `rename`, `fsync` of the directory (`F_FULLFSYNC` on macOS) | `FlushFileBuffers`, `MoveFileEx` with write-through |
| Control socket | Unix socket, peer user from `SO_PEERCRED` / `getpeereid` | AF_UNIX socket, peer user from the peer process (`SIO_AF_UNIX_GETPEERPID`) |
| Clean stop | `SIGINT`, `SIGTERM` | Ctrl+C, Ctrl+Break, closing the console, or the stop event of the process |
| Log reopen | `SIGHUP` | the reopen event of the process |
| Passphrase prompt | `/dev/tty` without echo | the console without echo |
| Default configuration | `~/.config/pqsm/node.conf`, `/etc/pqsm/relay.conf` | `%APPDATA%\pqsm\node.conf`, `%ProgramData%\pqsm\relay.conf` |

On Windows the events are named `pqsm-stop-PID` and `pqsm-reopen-PID` (in
the `Global\` namespace when the process may create it, else `Local\`);
`pqsm_test_signal PID stop|reopen` sets them, and sends `SIGTERM`/`SIGHUP`
on POSIX. Paths are UTF-8 on every system (the Windows programs run with
UTF-8 as their code page). Building with `-DPQSM_PORTABLE_POSIX=ON` on
Linux uses the calls of macOS (no `accept4`, `pipe2`, `SOCK_CLOEXEC`,
`MSG_NOSIGNAL`) to test them.

## Quick start

A relay:

```sh
cp examples/pqsm-relay.conf /etc/pqsm/relay.conf      # edit state_dir, listen_*, address
pqsm-relay -c /etc/pqsm/relay.conf run
pqsm-relay -c /etc/pqsm/relay.conf addresses           # what nodes put in their relay lists
```

A node (alice), then the same for bob:

```sh
cp examples/pqsm-node.conf ~/.config/pqsm/node.conf    # edit state_dir, relay = tcp:HOST:PORT
pqsm-node init                                         # asks for a passphrase
pqsm-node run &                                        # the daemon: publishes, retrieves
pqsm-node contact                                      # alice's Contact: pqsm1:...
```

Give your Contact to bob, and add his, through an authenticated channel
(in person, or a channel you already trust: see "Security notes"). A
Contact carries the Node Identifier and the relay list; without a relay
list for a Node Identifier nothing can be sent to it. Then:

```sh
pqsm-node add-contact pqsm1:...                        # bob's Contact
pqsm-node send <bob's Node Identifier> report.pdf --wait 60
# on bob's side (he learns alice's relay list from her first message):
pqsm-node receive --dir ~/received
```

## Configuration of pqsm-node

The file is `-c FILE`, else `$PQSM_NODE_CONFIG`, else
`~/.config/pqsm/node.conf`. Syntax: one `key = value` per line, `#`
comments, blank lines. Parsing is strict: an unknown key, a key given twice
(except `relay`), a malformed value, a control character or a line longer
than 4096 bytes is an error that names the line. Durations are seconds, or
a number with `s`, `m`, `h` or `d`; sizes are bytes, or a number with `K`,
`M` or `G` (powers of 1024); booleans are `yes`/`no`, `true`/`false`,
`on`/`off`. See `examples/pqsm-node.conf`.

| Key | Default | Meaning |
|-----|---------|---------|
| `state_dir` | required | Directory of the node state (created 0700; on Windows private, see "Operating systems"). |
| `presigned_dir` | `<state_dir>/presigned` | Directory of the pre-signed Revocations, apart from the private keys (put it on other media to keep a Revocation when the state is lost). |
| `passphrase_file` | none | File holding the passphrase or a key file (mode 0600, at most 4096 bytes; one trailing newline is ignored). Without it: `$PQSM_PASSPHRASE`, else the terminal. |
| `log_file` | standard error | Log file (0600, append). `SIGHUP` (Windows: the reopen event) reopens it. |
| `log_level` | `info` | `debug`, `info`, `warn` or `error`. |
| `kdf_log2_n` | 15 | scrypt cost log2(N) used by `init` (10 to 24; r = 8, p = 1). |
| `relay` | none | `tcp:HOST:PORT` or `udp:HOST:PORT` (IPv6 as `[addr]`), once per address, at most 16: the default relay list of own identity keys ("Relays of a Node"). A `udp` address needs a `tcp` address of the same host (Publish and retrieval use the stream). Keys whose list was set with `set-relays` keep it; the others follow changes of these lines at the next start (publishing at new relays first). |
| `suites` | `1, 2` | Supported suites; one identity key is created in each. |
| `transport` | `tcp` | `udp`: Sealed Messages go as datagrams while they fit (see "Transport" below). |
| `max_datagram` | 65507 | Largest datagram sent. |
| `max_message_size` | 1M | Largest Sealed Message sent or accepted (at least 65543). |
| `signed_prekey_interval` | 7d | The signed prekey is replaced at this age. |
| `signed_prekey_lifetime` | 14d | `not_after` of a new signed prekey (at most 29d). |
| `one_time_prekeys` | 100 | One-time prekeys stocked at each relay. |
| `one_time_prekeys_low` | 25 | Restock when a relay holds fewer than this. |
| `one_time_prekey_lifetime` | 29d | `not_after` of a new one-time prekey (at most 29d). |
| `rotation_interval` | 90d | Scheduled Rotation of each identity key at this age (0: never). |
| `rotation_to_relays` | yes | Send Rotations to relays too (relays then answer Fetches for the old Node Identifier with the Rotation). |
| `presign_revocation` | yes | Sign a Revocation for each new identity key and keep it in `presigned_dir`. |
| `replace_retired_keys` | yes | After a Revocation or an exposure, create a new identity key in the suite if none is usable. |
| `retired_key_grace` | 1d | A rotated identity private key is kept at least this long (and until it has retrieved once at each of its relays after it), to retrieve messages sent to it; a revoked one at most this long while its Retirement Notices are unsent. At most 29d (deleted no later than 30 days after retirement). |
| `follow_successors` | yes | Send to the verified successor of a rotated recipient. |
| `max_rotations_followed` | 4 | Bound on Rotations followed for one message. |
| `acknowledge_data` | yes | Acknowledge every accepted Data message. |
| `reliable_delivery` | yes | Resend unacknowledged Data in a new message. |
| `resend_interval` | 600 | Seconds before a resend. |
| `max_send_attempts` | 8 | Attempts before a job fails. |
| `answer_data_requests` | yes | Answer Data Requests from the offered files, or with Not Found. |
| `dedup_window` | 30d | A `data_id` delivered within this window is not delivered again. |
| `fetch_timeout` | 30 | Seconds before a Fetch without answer is abandoned and retried. |
| `self_check_interval` | 3600 | Fetch of the node's own Node Identifiers at each relay (finds Retirement messages it did not send). |
| `retrieval_interval` | 3600 | Each key retrieves again on a new connection at each of its relays at least this often (1s to 1d: SHOULD retrieve at least once a day). |
| `max_new_peers` | 1000 | Receive step 11: new peer records per window (0: unlimited). |
| `new_peer_window` | 3600 | The window of `max_new_peers`. |

## Configuration of pqsm-relay

The file is `-c FILE`, else `$PQSM_RELAY_CONFIG`, else
`/etc/pqsm/relay.conf`, with the same syntax. See
`examples/pqsm-relay.conf`.

| Key | Default | Meaning |
|-----|---------|---------|
| `state_dir` | required | Directory of the relay state (created 0700). |
| `log_file`, `log_level` | stderr, `info` | As for the node; `debug` logs one line per message. |
| `listen_tcp` | required | `HOST:PORT`, repeatable (`[::]:7400` for IPv6). |
| `listen_udp` | none | `HOST:PORT`, repeatable. |
| `address` | from the listeners | `tcp:HOST:PORT` / `udp:HOST:PORT`, repeatable: the relay's own addresses, as nodes write them in their relay lists. A Retrieve is accepted only for one of them (compared byte for byte). Without `address` lines they are derived from listeners with a specific host and their bound ports (a wildcard host is an error). |
| `suites` | `1, 2` | Suites the relay accepts. |
| `max_message_size` | 1M | Largest frame accepted on a stream (65543 to 1G). |
| `max_connections` | 1024 | Simultaneous TCP connections. |
| `max_output_buffer` | 64M | A connection whose unsent output exceeds this is closed. |
| `idle_timeout` | 3600 | A connection without input for this long is closed (TCP keepalive probes are not input; a dead connection is closed sooner by the keepalive, see "Transport"). |
| `mail_max_age` | 0 | Stored Sealed Messages are kept until retrieved; with a value, those older than this that nobody retrieved are deleted (a relay MAY do so under its storage limits). |
| `limit.source_messages_per_minute` | 6000 | Messages per minute from one network source. |
| `limit.source_bytes_per_minute` | 256M | Bytes per minute from one network source. |
| `limit.node_publish_per_minute` | 60 | Publish messages per minute for one Node Identifier. |
| `limit.node_fetch_per_minute` | 600 | Fetches per minute for one Node Identifier. |
| `limit.node_sealed_per_minute` | 6000 | Sealed Messages per minute to one Node Identifier. |
| `limit.node_max_one_time_prekeys` | 2000 | One-time prekeys stored per Node Identifier. |
| `limit.node_max_messages` | 10000 | Stored Sealed Messages per Node Identifier. |
| `limit.node_max_message_bytes` | 256M | Stored bytes per Node Identifier. |
| `limit.source_max_nodes` | 1000 | Node Identifiers a network source can make the relay store prekeys for. |
| `limit.source_max_message_bytes` | 1G | Stored bytes sent by one network source. |
| `limit.total_max_message_bytes` | 8G | Stored bytes in total. |
| `limit.source_challenges_per_minute` | 600 | Challenges per minute per network source (beyond it the connection is closed). |

Every limit can be 0 (unlimited). Rates are token buckets holding one
minute's worth. A network source is the peer's IP address. Retirement
statuses are never deleted to meet a limit, and a Revocation or Rotation is
never refused for a storage limit (only the per-source rate limit applies
to it).

## Command reference

### pqsm-node

```
pqsm-node [-c CONFIG] COMMAND [ARGS]
```

| Command | Effect |
|---------|--------|
| `init [--kdf-log2n N]` | Creates the state: one identity key per suite, a pre-signed Revocation of each. Asks for the passphrase twice on a terminal. Refuses an existing state. |
| `run [--ready-file FILE]` | Runs the daemon. `FILE` receives `pid` and `control` lines once it listens. `SIGINT`/`SIGTERM` (Windows: Ctrl+C, Ctrl+Break, the stop event) stop it cleanly (state committed, connections flushed); `SIGHUP` (Windows: the reopen event) reopens the log. |
| `id` | Own Node Identifiers: suite, Node Identifier, `active`/`rotated`/`revoked` (plus `exposed`, `deleted`), creation time. |
| `status` | Daemon state, keys (sequence, prekey counts, peers, relay list), connections, jobs, next deadline. |
| `peers` | Peers per own key with `last_sequence` and retirement status (successor, verified or not), and other Node Identifiers with a recorded status. |
| `relays` | Per own key: its relay list, a staged new list, the last Publish at each relay, the relays it retrieves from (removed relays included) with the last retrieval. Then the relay table: per peer Node Identifier its relay list, the Relay List sequence (or `Contact`), and the relay used for it. |
| `set-relays NODEID ADDR...` / `set-relays NODEID default` | Sets the relay list of an own key (1 to 16 `tcp:`/`udp:` addresses). The prekeys are published at the new relays first; the list takes effect once those Publish messages are written, and then goes to every peer in a Relay List. `default` makes the key follow the `relay` lines again. |
| `contact [NODEID]` | Prints the Contact (`pqsm1:` and base64url without padding) of a key, or of every usable key. Fails while the key's list waits for its Publish messages. |
| `add-contact pqsm1:...` | Records the relay list of a peer's Contact (replacing a recorded list, keeping its Relay List sequence). |
| `publish` | Publishes the prekeys of every usable key at every relay of its list (also done automatically). |
| `send NODEID [FILE\|-] [--suite N] [--wait SECONDS]` | Sends a file or standard input as Data. Prints the job and its `data_id`. `--wait` waits until it is acknowledged (exit 0), failed (1) or the time is over (4). |
| `offer FILE` | Offers a file for Data Requests; prints its `data_id`. |
| `request NODEID DATA_ID [--suite N] [--wait SECONDS]` | Sends a Data Request; the Data arrives in the inbox. |
| `receive [--dir DIR] [--wait SECONDS]` | Moves received Data out of the inbox: without `--dir`, the oldest to standard output and its metadata to standard error; with `--dir`, all of them into `DIR` (named by `data_id`, with a `.meta` file). Exit 3 if there is nothing. Needs no passphrase. |
| `jobs`, `job ID` | Outgoing jobs: kind, state (`waiting`, `fetching`, `awaiting-ack`, `done`, `failed`), recipient (and the successor followed), attempts, result. |
| `rotate [NODEID]` | Rotates a key now (every usable key if none is named). |
| `revoke NODEID` | Revokes a key: signs a Revocation, or uses the pre-signed one if the private key is gone. |
| `check` | Fetches the node's own Node Identifiers at the relays of each key now. |

Commands other than `init`, `run` and `receive` go to the running daemon
over `<state_dir>/control.sock` (0600; the daemon accepts only the same
user, checked with `SO_PEERCRED`, `getpeereid` or, on Windows, the user of
the peer process). If no daemon runs, they open the state
themselves (the passphrase is needed), and what they queue is sent by the
daemon when it runs. Exit status: 0 success, 1 error, 2 usage.

### pqsm-relay

```
pqsm-relay [-c CONFIG] run [--ready-file FILE]
pqsm-relay [-c CONFIG] addresses
```

`run` creates the state directory on first use. `FILE` receives `pid`, one
`address tcp:HOST:PORT` / `address udp:HOST:PORT` line per own address and
one `tcp PORT` / `udp PORT` line per listener (useful with port 0). Signals
as for the node. A failure to write its state stops the relay (its memory
would be ahead of its disk). `addresses` prints the relay's own addresses.

## What the node does

The daemon runs the library's policy engine (`Agent`, `src/agent.cpp`) on
an event loop. The engine performs no I/O: it queues frames for relays and
items for the inbox, and the daemon commits the state to disk before
any of them leaves the process. Timers come from `Agent::nextDeadline()` and
`Agent::tick()`, also in `Node` and `Relay`.

### Relays of a key

Each identity key has a relay list of 1 to 16 addresses. A new list is
staged: the key's prekeys are published at its new relays, the list
takes effect once those Publish messages are written (so a relay is never
advertised before it holds the prekeys), and then a Relay List (content
type 0x05, never acknowledged) goes to every peer. A Relay List also goes
to each peer before the first message of a key. For every relay removed
from the list, the key keeps retrieving there until it has retrieved once
at least 30 days after its last Publish there.

### Prekeys

The node sends a full Publish (signed prekey and `one_time_prekeys`
one-time prekeys) to each relay of the list. After each retrieval at a
relay, it restocks one-time prekeys there when fewer than
`one_time_prekeys_low` of those it published there are unused and
unexpired; the relay does not report its stock, so the node counts what
it published and what it received. Publish messages are split so that
each `body_length` is at most 65535. The signed prekey is replaced every
`signed_prekey_interval` (default 7 days) and published at once. Every
`self_check_interval` the node sends a Fetch for each of its keys to
each relay of the key; if it gets no Bundle, or a Bundle with an older
signed prekey, it publishes there again. The private key of a one-time
prekey is deleted when a message to it is accepted, and no later than two
days after its `not_after`.

### Sending

A message needs a relay list for the recipient, from a Contact, a Relay
List, or inherited by a verified successor. Each message is a job: a
Fetch for the recipient at a relay of its list (one Bundle per message;
one Fetch per suite while the recipient's suite is unknown), the Sealed
Message to the relay that gave the Bundle, then the wait for the
Acknowledgment. Each recipient has one relay, kept until it does not
answer (connection refused or a Fetch timeout); the node then uses the
next relay of the list. Without an Acknowledgment the content is sent
again in a new message after `resend_interval`, up to
`max_send_attempts` times.

### Receiving

Each own key that can sign retrieves at each of its relays on its own
connection: Retrieve Request, Challenge, Retrieve (signed over the
relay's address as written in the list), batch 0 with every stored
message, Retrieval End, then later batches as messages arrive. Each batch
is processed (the 12 receive steps) and then acknowledged with a
Retrieval Ack, after which the relay deletes it. A batch with a message
rejected only by the step-11 limit on new peer records is not
acknowledged: the node closes the connection and retrieves again on a new
one. A new retrieval starts at least every `retrieval_interval`, and a
failed one is retried with backoff. Accepted Data goes to the inbox (a
repeated `data_id` is not delivered twice) and is acknowledged; Data
Requests are answered; Acknowledgments close jobs.

### Transport

The node uses one transport per recipient. With `transport = udp` it
sends datagrams to the `udp` address of the same host as the relay used,
as long as every message to that recipient fits, and switches to the
stream for good at the first message that does not. Fetches, Publish
messages and retrieval always use the stream; the relay rejects a Fetch,
Retrieve Request or Retrieve received over UDP.

Every TCP connection of the node and of the relay uses TCP keepalive: a
probe after 60 seconds without traffic, then every 15 seconds; four
unanswered probes fail the connection. A retrieval connection only
receives, so without the probes a connection that died silently (a NAT,
firewall or load balancer that dropped it as idle, a peer that lost
power) would look open until `retrieval_interval`, and the messages the
relay pushed on it would wait for the next retrieval. With them the node
notices within about two minutes and retrieves again on a new
connection, and the probes keep such middleboxes from dropping an idle
connection (an AWS Network Load Balancer drops one after 350 seconds).

### Retiring own keys

Every `rotation_interval` (default 90 days) a key is rotated. The
successor is created with the retired key's relay list, its pre-signed
Revocation is stored, and its prekeys are published at the retired key's
relays (and kept published there for at least 30 days while those relays
are in its list). Only then is the Rotation sent to every relay (if
`rotation_to_relays`) and, as a Retirement Notice, to every peer.

`revoke` sends the Revocation to every relay and every peer and deletes
the prekey private keys at once.

A rotated key keeps retrieving with its own identity key. Its private key
is deleted once its Retirement Notices are sent, `retired_key_grace` has
passed and it has retrieved once at each of its relays after that, and in
any case 29 days after the Rotation. The private key of a revoked key is
deleted once its Notices are sent or after `retired_key_grace`. Every
prekey private key is deleted within 30 days. Retirement messages and
Notices are queued durably and sent again until written; Notices are jobs
with the resend rules of any message.

### Exposure

A Revocation or Rotation of an own key that the node did not send, found
by the periodic self-check Fetch or in a peer's Notice, marks the key
exposed. The node then sends to every relay and peer a new Revocation if
it holds the private key, else the pre-signed one, else the copy of its
own first Rotation. It drops any queued Publish of the key, and creates a
new identity key if `replace_retired_keys` is set.

### Following successors

A relay answers a Fetch for a rotated recipient with the Rotation. The
node records the status and, if the successor is verified, sends to the
successor, at most `max_rotations_followed` times per message. When it
accepts a Rotation with a verified successor, or verifies the successor
later, the relay list of the retired Node Identifier is recorded for the
successor, without a sequence, if the table has none for it. A successor
that is not verified, a revoked recipient, or a suite without a usable
key fails the job.

## On-disk format

Implementation-specific (not part of the specification). Every file is
written atomically: a temporary file in the same directory, `fsync`,
`rename`, `fsync` of the directory. Files are 0600 and directories 0700,
owned by the user; anything else is refused at start. A lock
(`flock` on `<dir>/lock`) keeps a second process out. On Windows the same
with the calls and access control lists of "Operating systems".

### Node

```
<state_dir>/node.state       sealed container, kind 1: the state
<state_dir>/node.anchor      sealed container, kind 3: the generation last committed
<presigned_dir>/revocations  sealed container, kind 2: pre-signed Revocations
<state_dir>/inbox/           received Data: <id>.data (payload) and <id>.meta (text)
<state_dir>/offers/          files offered for Data Requests, named by data_id
<state_dir>/control.sock     control socket of the running daemon
```

Sealed container (all integers big-endian):

| Bytes | Field |
|------:|-------|
| 8 | magic `PQSMSEAL` |
| 2 | format version, 1 |
| 1 | kind: 1 node state, 2 pre-signed Revocations, 3 anchor |
| 1 | KDF, 1 = scrypt |
| 1 | log2(N), 10 to 24 |
| 4 | r (1 to 32) |
| 4 | p (1 to 16) |
| 32 | salt |
| 16 | key check |
| 8 | generation |
| 24 | nonce |
| 4 | ciphertext length |
| n | XChaCha20-Poly1305 ciphertext and tag; the 105 header bytes are the associated data |

Keys: `master = scrypt(passphrase, salt, N, r, p, 32)`;
`key check = HKDF-SHA256(master, "", "PQSM-impl-storage-v1 key check", 16)`;
`file key = HKDF-SHA256(master, "", "PQSM-impl-storage-v1 file key" || 0x00 || kind, 32)`.
The three files share the salt and cost. A wrong passphrase is reported
from the key check; any other change fails authentication and is reported
as corruption. A version other than 1, an unknown KDF, or a cost below
log2(N) = 10 (a downgraded file) is refused.

Rollback: each commit writes `node.state` with generation g + 1, then
`node.anchor` with g + 1. At start a state older than its anchor is
refused; a state one generation ahead (a crash between the two writes) is
accepted and the anchor is brought up to date. The state records the
generation of the pre-signed file it refers to, and an older pre-signed
file is refused. The anchor detects a state file restored on its own; it
does not detect a whole directory restored from a backup.

The plaintext of `node.state` is `uint64 presigned_generation` followed by
the agent state (`Agent::exportState`, version 1): the node state
(`Node::exportState`, version 1, in `src/node_state.cpp`: per suite and per
identity key the creation time, identity seeds when held, `seed_prefix`,
signed-prekey id, next `prekey_id`, sequence, every prekey with kind, id,
`not_after`, private key, signature, creation and replacement times, the
peer records with `last_sequence`, the owner's retirement data with the
Retirement messages sent and accepted and the first Rotation, the key's
relay list and the time of its last Publish at each relay; per suite the
retirement table, outstanding Fetches, held Bundles, used one-time
prekeys of others and the relay table (N, RelayList, optional sequence);
the peer-creation times of step 11), then the durable outgoing queue (by
relay address), jobs, inbox, successors, transport per recipient,
delivered `data_id`s, staged relay lists, the keys that follow the
configured list, one-time prekeys published per relay, the relay used per
recipient, the peers that have each key's current list, the id counter and
the last self-check.
Every map is in strictly increasing order and every count is bounded by the
remaining input; derived values (Node Identifiers, prekey public keys,
signatures of own Prekey Records) are recomputed and compared. Anything
else is refused.

The pre-signed file holds `uint16 version (1), uint32 n`, then per entry
`uint8 suite, NodeID[32], uint32 length, Revocation`; each must be a valid
Revocation of its key. It holds no private key.

Received payloads in `inbox/` and offered files in `offers/` are not
encrypted: they are what the user receives and sends.

### Relay

```
<state_dir>/relay.meta                    format version (empty payload)
<state_dir>/retired/<ss>-<N>              retirement status and its Retirement messages
<state_dir>/published/<ss>-<N>            time of the last Publish with a valid signed prekey
<state_dir>/nodes/<ss>-<N>/entry          identity key, signed Prekey Record, source
<state_dir>/nodes/<ss>-<N>/seen           one-time prekey_ids ever stored, with not_after
<state_dir>/nodes/<ss>-<N>/otp-<id>       one stored one-time Prekey Record
<state_dir>/mail/<N>/<id>                 one stored Sealed Message, its time and source
```

`ss` is the suite in two hex digits, `N` the Node Identifier in hex. Each
record is `"PQSMRREC" || uint16 version (1) || uint8 type || payload ||
SHA-256 of all of it`. Relay data is public or encrypted end to end, so
the records are not encrypted. Every change is written before its effect
(a Bundle is sent only after its one-time prekey's deletion is durable; a
new one-time prekey's id is durable before the record). At start, a
leftover of an interrupted deletion (prekeys of a retired Node Identifier,
a node directory without `entry`, mail to a revoked Node Identifier) is
deleted; any other inconsistency, unexpected file, bad checksum or version
stops the relay.

## Security notes

The implementation has had no independent security audit, and the
protocol is an Internet-Draft under development.

Give your Contact to peers, and obtain theirs, through a channel that
authenticates them. PQSM authenticates messages to a Node Identifier, not
to a person. The relay list of a Contact is not signed: a wrong one can
only make messages undeliverable, since they are still encrypted to the
prekeys of the Node Identifier.

The state is only as strong as the passphrase against offline guessing
(scrypt, default N = 2^15, r = 8, p = 1). Use a long passphrase or a
random key file. `$PQSM_PASSPHRASE` is visible to other processes of the
same user and is meant for automation.

Not encrypted at rest: received payloads in `inbox/`, offered files, logs
(which contain Node Identifiers, sizes, relay addresses and timings,
never keys or content) and relay state.

A complete copy of an old state directory, restored as a whole, is not
detected. Restoring an old state can make the node reuse one-time
prekeys, accept replays and forget retirements. Never do it.

Pre-signed Revocations are kept in `presigned_dir`, which holds no
private key. Put it on separate media to be able to revoke a key whose
state is lost.

Private keys are wiped from memory when freed. The process is not
protected against a local attacker running as the same user (core dumps,
`ptrace`); consider disabling core dumps.

Relays see which Node Identifiers fetch and receive, the sizes and the
times. The sender of a Sealed Message is hidden inside it. Use an
anonymity network if that matters.

Relays are not trusted for confidentiality or authenticity. A malicious
relay can drop, delay or replay messages, and hand out a one-time prekey
twice; the recipient then rejects the second message.

## Conformance: MUSTs and SHOULDs

Each normative statement of the specification, where it is implemented
and where it is tested. Tests are in `tests/`; e2e tests run the daemons as
processes (`tests/e2e/e2e.sh`).

| Section, statement | Implemented in | Tested in |
|--------------------|----------------|-----------|
| Suites: MUST support 0x01, SHOULD support 0x02 | `suite.hpp`, `crypto.cpp` (both) | `test_kat`, `test_vectors`, every test for both suites |
| Signatures: SHOULD use hedged ML-DSA | `crypto.cpp` (hedged except test vectors) | `test_kat` |
| Node Identifiers: regenerate a key whose Node Identifier is `ZERO_ID` | `node.cpp` `createKey` | `test_node` |
| Prekeys: signed prekey SHOULD be replaced every 7 days; `not_after` at most 29 days (both kinds); delete signed prekey private key within 30 days of replacement or expiry; one-time prekey private key deleted on acceptance and no later than two days after `not_after` | `node.cpp` (`kOneTimePrekeyGrace`), `agent.cpp` `tick` (`signed_prekey_interval`) | `test_node` (lifetimes, a message retrieved after `not_after` still decrypted), `test_timers` |
| Relay Addresses and Contacts: RelayAddress transport 0x01/0x02, port not 0, host_length at least 1; RelayList count 1 to 16, no duplicates, at most 4145 bytes; Contact; text form `pqsm1:` + base64url without padding | `wire.cpp` (`decodeRelayList`, `decodeContact`, `contactText`, `parseContactText`, `base64Url*`) | `test_retrieval` (every rule), `test_config`, fuzz |
| Relays of a Node: per key a relay list and the last Publish per relay; keep retrieving at a removed relay until 30 days after the last Publish there and once after; publish before advertising; send the Relay List to peers on change and before the first message | `node.cpp` (`setRelayList`, `notePublished`, `retrievalRelays`, `noteRetrieved`), `agent.cpp` (staged lists, `listChanged`, `list_sent_`) | `test_agent` (new list, 30 days), e2e `relays` |
| Relays of a Node: relay table per suite; a Contact replaces the list and keeps the sequence; a Relay List recorded only without a sequence or with a greater one; a verified successor inherits N's list without a sequence; no relay list, no sending | `node.cpp` (`addContact`, step 12, `inheritRelays`), `agent.cpp` (`sendData` refuses) | `test_retrieval`, `test_agent`, e2e `tcp`, `rotation` |
| Relays of a Node: Fetch at a relay of the list; the Sealed Message to the relay that gave the Bundle; one relay per recipient, another only when it does not answer | `agent.cpp` (`relayFor`, `switchRelay`, `sendJob`) | `test_agent` (one relay per recipient, Bundle's relay), e2e `relays` |
| Relays of a Node: after a Rotation publish the successor's prekeys at the retired key's relays for at least 30 days | `agent.cpp` `rotate` (the successor inherits the list) | `test_agent`, e2e `rotation` |
| Content type 0x05 Relay List: step 7 rejects an invalid RelayList; never acknowledged | `wire.cpp` `contentOk`, `node.cpp` `answer` | `test_retrieval`, `test_agent`, `test_wire` |
| Outer Header: flags 0x00; reject unknown version, type, suite, flags; no trailing bytes | `wire.cpp` `decodeHeader` | `test_wire`, fuzz |
| Sealed Message, Inner Message, content types: length rules | `wire.cpp` | `test_wire`, `test_node`, fuzz |
| Publish: `body_length`, kinds; relay MUST reject | `wire.cpp`, `relay.cpp` | `test_wire`, `test_node` |
| Fetch, Bundle, Revocation, Rotation: length rules | `wire.cpp` | `test_wire`, fuzz |
| Encryption: new encapsulation per message | `crypto.cpp` `HpkeSender` | `test_security` |
| Sequence numbers: strictly increasing, never backwards (also across restarts) | `node.cpp`, persisted in `node_state.cpp` | `test_node`, `test_persistence` |
| Node State: never delete a peer record or decrease `last_sequence`, a retirement entry or an own Node Identifier, also across restarts | `node.cpp`, `node_state.cpp`, `storage.cpp` | `test_persistence` (restart at every boundary), `test_storage` (rollback refused) |
| Receiving: the 12 steps | `node.cpp` `receive` | `test_node`, `test_security`, `test_retirement`, fuzz |
| Relay: compute NodeID, reject retired, discard invalid records; one-time prekey removed when handed out, never twice, never expired; SHOULD delete expired | `relay.cpp`, durable in `relay_store.cpp` | `test_node`, `test_retirement`, `test_storage` (relay restart), `test_timers` |
| Relay: store Sealed Messages until retrieved; reject one whose receiver has no Publish with a valid signed prekey accepted in the last 30 days; MAY delete unretrieved messages under storage limits; no forwarding to other relays | `relay.cpp` `onSealed`, `published_` (durable `published/` records) | `test_retrieval`, `test_node`, `test_storage` |
| Relay MUST NOT modify a message | `relay.cpp` (stored and handed out as received) | `test_transport`, `test_retrieval` |
| Retrieving Stored Messages: Challenge of 32 random bytes, valid 60 seconds, single use, only the last of the connection; Retrieve checks `relay` against own addresses, NodeID of `ik` against the request, not revoked, signature over `retrieve_signed_data`; rotated keys retrieve with their own key; batch 0 then Retrieval End; Ack deletes the batch; unknown Ack ignored; later batches after the Ack, only unsent messages; one retrieval per connection | `relay.cpp` (`handleRetrieval`, `pollRetrieval`), `net.cpp` | `test_retrieval` (each rule), `test_transport` (over TCP), `test_timers`, `test_limits`, fuzz (state machine), e2e `tcp` |
| Retrieving: node acknowledges each processed batch, does not acknowledge one with a message rejected only by step 11 (new connection); SHOULD retrieve from each relay at least once a day | `agent.cpp` (`onRetrievalFrame`, `retrieval_interval`) | `test_agent`, e2e `limit` |
| Relay retirement: reject invalid or no-change; status changes only per the table; SHOULD NOT delete statuses; SHOULD NOT store or hand out messages to a revoked Node Identifier, SHOULD delete them | `relay.cpp`, `relay_store.cpp` (completed at load) | `test_retirement`, `test_limits`, `test_storage` |
| Processing a Bundle: SHOULD consider a Fetch unanswered after a timeout; MUST reject unsolicited Bundles | `node.cpp`; `agent.cpp` (`fetch_timeout`, retry) | `test_node`, `test_persistence` |
| Sending: MUST NOT send to a retired Node Identifier; MUST NOT encrypt twice to a one-time prekey (also across restarts) | `node.cpp` `send`; `agent.cpp` (one message per Bundle) | `test_node`, `test_security`, `test_persistence` |
| Retiring: SHOULD retire a possibly exposed key | `agent.cpp` (exposure response, `revoke`) | `test_agent`, e2e `exposure`, e2e `revocation` |
| Retiring own key: SHOULD send Retirement message to relays and Notices to peers; SHOULD publish successor prekeys before the Rotation; MUST NOT sign a Rotation when exposure is suspected; MUST NOT sign/publish after retirement; only the first Rotation, never after a Revocation; delete identity key after Notices (SHOULD) and within 30 days (MUST); prekey keys within 30 days; after a Revocation SHOULD delete every private key; SHOULD pre-sign a Revocation; SHOULD rotate when only the prekey private keys were exposed | `node.cpp` (owner rules), `agent.cpp` (`rotate`, `revoke`, `distribute`, `retiredKeyHousekeeping`, `presign`), `storage.cpp` (pre-signed file apart) | `test_retirement`, `test_agent`, `test_timers` (scheduled Rotation, order of Publish and Rotation), e2e `rotation`, `revocation` |
| Processing a Retirement message: rules 1-3; MUST NOT treat an unverified `new_node_id` as successor; MUST NOT Fetch a revoked Node Identifier; SHOULD Fetch the successor before trusting it; treat an own key as exposed and SHOULD send the Revocation (or pre-signed, or own first Rotation); automatic followers MUST bound Rotations followed | `node.cpp`, `agent.cpp` (`followOrFail`, `onRetirement`, `checkSelf`) | `test_retirement`, `test_agent`, e2e `rotation`, `exposure` |
| Message Exchanges: SHOULD answer Data Requests; MUST NOT acknowledge an Acknowledgment, a Retirement Notice or a Relay List; answers go through a Bundle fetched at a relay of the sender's list; no response to a rejected message | `node.cpp` `answer`, `agent.cpp` `onAccepted` | `test_node`, `test_agent` |
| Transport: a message not fitting a datagram MUST go over a stream; relay MUST reject a Fetch, Retrieve Request or Retrieve over an unverified datagram transport; SHOULD use one transport per recipient; MUST accept `body_length` up to 65535; SHOULD split Publish at 65535 | `net.cpp`, `relay.cpp`, `agent.cpp` (`sendJob`), `node.cpp` `makePublish` | `test_transport`, `test_retrieval`, `test_agent`, e2e `udp` |
| Security: SHOULD use signed prekeys with one-time prekeys; SHOULD replace keys | `agent.cpp` (stock, restock, schedules) | `test_agent`, `test_timers` |
| Security: reliable delivery SHOULD acknowledge every accepted Data and resend | `agent.cpp` (`acknowledge_data`, `reliable_delivery`) | `test_agent`, e2e `tcp`, `udp`, `restart` |
| Security: SHOULD limit records per identity; node SHOULD limit the rate of new peer records (step 11) | `relay.cpp` `RelayLimits`; `node.cpp` `max_new_peers` | `test_limits` |
| Security: relays SHOULD limit storage and rate per source and per Node Identifier, SHOULD NOT delete retirement statuses | `relay.cpp`, `config.cpp` | `test_limits` (one test per limit) |
| Security: SHOULD store private keys in protected storage | `storage.cpp` (scrypt + XChaCha20-Poly1305, 0600/0700, lock) | `test_storage` |
| Security: SHOULD send the Retirement message to relays as well as peers | `agent.cpp` `distribute` | `test_agent` |
| Security: anonymity network, binding Node Identifiers to identities | deployment and application matters | not applicable |

## Library and tests

* `include/pqsm/`, `src/`: `wire` (codecs, signed data, validity rules),
  `crypto` (BoringSSL wrappers, RAII, wiped secrets, scrypt, HKDF, AEAD),
  `retirement` (status table), `node` (`Node`: 12 receive steps, owner
  rules, relay table; `node_state.cpp`: its persistent encoding), `relay`
  (`Relay` with limits and retrieval; `relay_store`: its durable storage),
  `storage` (sealed containers, atomic files, node store), `agent` (policy
  engine), `config`, `transport` and `net` (framing, sockets, non-blocking
  connections, `RelayServer`), `os` (the operating system layer:
  `os_posix.cpp`, `os_windows.cpp`).
* `apps/`: `pqsm-node`, `pqsm-relay` (`apps/windows/`: the manifest of the
  Windows programs).
* `ci/`: the builds of the workflow (see "Building").
* `tests/` (ctest):
  * `test_kat`: official known-answer tests (below).
  * `test_wire`, `test_node`, `test_retirement`, `test_security`,
    `test_transport`, `test_vectors`: the protocol (codecs, receive steps,
    prekeys, retirement rules, replay and prekey reuse, forgeries, sizes,
    sockets, `RelayServer` with retrieval in batches over TCP, vectors).
  * `test_storage`: containers, wrong passphrase, corruption at every byte,
    downgraded and newer versions, rollback, crash between write and rename
    and between state and anchor, permissions, lock; relay store restart,
    corruption, interrupted deletion.
  * `test_persistence`: restart at every operation boundary (node and
    agent), replay after restart, one-time prekey reuse after restart,
    retirement statuses kept, strict parsing, through the encrypted store.
  * `test_timers`: injected clock: prekey expiry, 7-day signed prekey
    replacement, 90-day scheduled Rotation with the successor's Publish
    first, deletion of retired keys, resend and Fetch deadlines, relay
    expiry of messages, prekeys and Challenges.
  * `test_limits`: one test per relay limit, Retirement messages never
    refused for storage, step 11 limit.
  * `test_retrieval`: RelayAddress, RelayList and Contact codecs and
    validity, text forms, retrieval message bodies and
    `retrieve_signed_data`; the relay table (Contact, Relay List sequence,
    step 7, inheritance by a verified successor); the relay's 30-day
    Publish rule; retrieval: batches, Acks, every rejection of a Retrieve,
    the 60-second and single-use Challenge, rotated and revoked keys,
    datagram rejection, rate limit.
  * `test_agent`: Data and Acknowledgment, resend, failure, transport per
    recipient, following verified successors and its bound, unverified
    successor, revoke with and without the private key, exposure response,
    Data Requests, Publish split and restocking; no sending without a relay
    list, Contacts, Relay Lists (once per list, never acknowledged, smaller
    sequence ignored), a new relay list (Publish first, peers move, the
    removed relay retrieved for 30 days), one relay per recipient and
    switching, the Bundle's relay, successor relays after a Rotation, the
    step-11 batch not acknowledged, `retrieval_interval`, the self-check
    that publishes again, list validation.
  * `test_config`: values, errors, the example files.
  * `e2e_tcp`, `e2e_udp`, `e2e_restart`, `e2e_rotation`, `e2e_revocation`,
    `e2e_exposure`, `e2e_relays`, `e2e_limit`: real `pqsm-relay` and
    `pqsm-node` processes; Contacts are exchanged with `contact` and
    `add-contact`. `relays` moves a node to a second relay (`set-relays`)
    and checks the Relay List, the new relay used by the peer, and the end
    of retrieval at the removed relay 30 days later; `limit` checks a batch
    not acknowledged because of step 11 and retrieved again. The test clock
    (`PQSM_TEST_CLOCK_FILE`, seconds added to the system clock) moves
    days ahead; `pqsm_test_attacker` plays an attacker with a copy of a
    node's state who rotates its key; `pqsm_test_signal` stops the daemons.
    `E2E_KEEP=1` keeps the logs. On Windows they run in the shell of Git
    for Windows; `PQSM_E2E_WRAPPER` (e.g. `wine`) runs Windows programs
    from another system.
  * `demo_inproc`: nodes and a relay in one process.
* `fuzz/fuzz_receive.cpp`: libFuzzer target over every decoder,
  `Node::receive`, `processBundle`, `processRetirement`, `Relay::handle`
  over both transports and the framing, and every parser of the
  implementation: node state, agent state, pre-signed file, container
  header, relay records and their payloads, both configuration files;
  RelayAddress, RelayList, Contact, their text forms and base64url; the
  retrieval message bodies; and the relay's retrieval state machine driven
  by the input as a sequence of operations on several connections
  (batches numbered in order, End counts, nothing sent twice on a
  connection, no batch before the previous Ack, storage only shrinking on
  an Ack). It checks round-trips and the retirement rules.

### Known-answer tests

All of these run against BoringSSL:

* draft-ietf-hpke-pq-05 Appendix A.5, MLKEM768-X25519 with HKDF-SHA256 and
  ChaCha20Poly1305: DeriveKeyPair (pkRm, skRm), `enc` from ikmE, all 10
  encryptions and all 5 exports (the algorithms of suites 0x01 and 0x02).
* draft-ietf-hpke-pq-05 A.2 (ML-KEM-768) and A.3 (ML-KEM-1024).
* draft-irtf-cfrg-concrete-hybrid-kems-03 Appendix A.2, all 10
  MLKEM768-X25519 vectors (key derivation, EncapsDerand, Decaps).
* RFC 9180 A.1.1, A.2.1 and A.3.1 (base mode).
* RFC 8032 7.1 TEST 1-3, and S + L rejected.

BoringSSL's X-Wing returns an error when the X25519 output is all zero (a
small-order point); the hybrid-KEM drafts have no such check. Such a
message is rejected at step 6.

## Test vectors

`test-vectors.json` comes from `pqsm_gen_vectors test-vectors.json`, and
`test_vectors` checks that it reproduces byte for byte. For each suite it
contains:

* the identity seeds and keys, and the NodeIDs;
* every prekey, with its ikm, private key, public key and record;
* the Publish messages and three Bundles;
* three Sealed Messages: Data and Data Request (alice to bob, through bob's
  one-time prekeys) and an Acknowledgment (bob to alice, through alice's
  signed prekey), each with `ikmE`, `info`, `aad`, `enc`, the Inner
  Message, the ciphertext and the full bytes;
* under `retirement`, a Revocation of alice, a Rotation to carol (same
  suite) and a Rotation to dave (the other suite), each with its signed
  data and signatures; for a Rotation `new_suite`, `new_node_id`, the
  Successor structure, the `successor` field, its SHA-256,
  `rotation_signed_data` and `signature`;
* two Retirement Notices: alice to bob carrying her Rotation to carol
  (sequence 3, signed with the retired key), and carol to bob carrying
  alice's Revocation.

Determinism:

* Seeds: `seed(node,label,n) = SHA256("PQSM-PoC-test-seed" || 0x00 || node
  || 0x00 || label || 0x00 || uint32(i))` for i = 0, 1, ..., truncated to
  n bytes.
* Ed25519 signing is deterministic. ML-DSA-65 signatures use the
  deterministic variant (rnd = 0^32) only for vectors, through
  BoringSSL's exported internal `BCM_mldsa65_sign_internal`
  (`src/det_sign.cpp`); protocol use is always hedged.
* Prekeys: HPKE `DeriveKeyPair(ikm)`. Encapsulation:
  `EVP_HPKE_CTX_setup_sender_with_seed_for_testing` with a 64-byte `ikmE`.
* The clock is fixed at 1798761600 (2027-01-01).

## License

Copyright (C) 2026 Isak Ruas.

This implementation is licensed under the GNU Affero General Public
License, version 3 only (`AGPL-3.0-only`, the file `LICENSE`). Whoever
distributes the programs, modified or not, must pass on the source under
the same license; whoever runs a modified `pqsm-node` or `pqsm-relay`
that users interact with over a network must offer those users its
source (section 13).

Isak Ruas, the sole copyright holder, also offers commercial licenses
for uses that cannot meet these conditions (a closed product, a modified
relay or node run as a service without publishing its source). See
`NOTICE`.

Contributions to `poc/` are accepted under the Contributor License
Agreement in `CLA.md`. BoringSSL, linked into the programs, is licensed
under the Apache License 2.0 (`NOTICE`).

The specification and the formal models elsewhere in this repository are
Contributions to the IETF under its own terms (`../CONTRIBUTING.md`).
