#!/bin/sh
# SPDX-FileCopyrightText: 2026 Isak Ruas
# SPDX-License-Identifier: AGPL-3.0-only
# End-to-end tests with real daemons as processes (pqsm-relay, pqsm-node).
#   e2e.sh SCENARIO BIN_DIR
# Scenarios: tcp udp restart rotation revocation exposure relays limit
# Runs on POSIX systems and, with the shell of Git for Windows, on Windows.
# PQSM_E2E_WRAPPER (for example "wine") runs Windows programs (BIN/*.exe)
# from another system.
set -eu
SCENARIO=$1
BIN=$2

T=$(mktemp -d "${TMPDIR:-/tmp}/pqsm-e2e-$SCENARIO-XXXXXX")
chmod 700 "$T"

# The programs, as commands: through the wrapper when there is one.
if [ -n "${PQSM_E2E_WRAPPER:-}" ]; then
  mkdir "$T/bin"
  for p in pqsm-node pqsm-relay pqsm_test_attacker pqsm_test_signal; do
    printf '#!/bin/sh\nexec %s "%s" "$@"\n' "$PQSM_E2E_WRAPPER" "$BIN/$p.exe" > "$T/bin/$p"
    chmod 755 "$T/bin/$p"
  done
  BIN="$T/bin"
fi
NODE="$BIN/pqsm-node"
RELAY="$BIN/pqsm-relay"
ATTACKER="$BIN/pqsm_test_attacker"
SIGNAL="$BIN/pqsm_test_signal"
# A path as the programs read it in configuration files and the environment
# (C:/... in the shell of Git for Windows; arguments are converted by the shell).
npath() { if command -v cygpath > /dev/null 2>&1; then cygpath -m "$1"; else printf '%s' "$1"; fi; }
PIDS=""
cleanup() {
  status=$?
  for p in $PIDS; do kill "$p" 2>/dev/null || true; done
  for p in $PIDS; do wait "$p" 2>/dev/null || true; done
  if [ "$status" -ne 0 ]; then
    for f in "$T"/*.log; do [ -f "$f" ] && { echo "---- $f"; tail -n 60 "$f"; }; done
    echo "FAILED: $SCENARIO"
  fi
  # E2E_KEEP=1 keeps the directory (logs, state) for inspection.
  if [ -n "${E2E_KEEP:-}" ]; then echo "kept: $T"; else rm -rf "${T:?}"; fi
  exit "$status"
}
trap cleanup EXIT INT TERM

fail() { echo "FAIL: $*"; exit 1; }
# wait_for SECONDS COMMAND...: until the command succeeds.
wait_for() {
  n=$(( $1 * 10 )); shift
  while [ "$n" -gt 0 ]; do
    if "$@" >/dev/null 2>&1; then return 0; fi
    sleep 0.1; n=$((n - 1))
  done
  return 1
}
contains() { grep -q -- "$2" "$1"; }

# The test clock: every process adds this many seconds to the system clock.
export PQSM_TEST_CLOCK_FILE="$(npath "$T/clock")"
echo 0 > "$T/clock"
# (On Windows the rename fails while a program has the file open: retry.)
advance() {
  echo $(( $(cat "$T/clock") + $1 )) > "$T/clock.new"
  until mv -f "$T/clock.new" "$T/clock" 2> /dev/null; do sleep 0.05; done
}

# start_relay [NAME]: a relay listening on 127.0.0.1 (its own addresses are
# derived from the listeners); sets NAME_TCP and NAME_UDP (default: relay_).
start_relay() {
  rn=${1:-relay}
  eval "rtcp=\${${rn}_TCP:-0}; rudp=\${${rn}_UDP:-0}"
  cat > "$T/$rn.conf" <<EOF
state_dir = $(npath "$T/$rn")
listen_tcp = 127.0.0.1:$rtcp
listen_udp = 127.0.0.1:$rudp
log_file = $(npath "$T/$rn.log")
log_level = debug
EOF
  rm -f "${T:?}/${rn:?}.ready"
  "$RELAY" -c "$T/$rn.conf" run --ready-file "$T/$rn.ready" &
  eval "PID_$rn=$!"
  PIDS="$PIDS $!"
  wait_for 30 test -s "$T/$rn.ready" || fail "relay $rn did not start"
  eval "${rn}_TCP=$(awk -F: '/^address tcp:/{print $3}' "$T/$rn.ready")"
  eval "${rn}_UDP=$(awk -F: '/^address udp:/{print $3}' "$T/$rn.ready")"
  eval "[ -n \"\$${rn}_TCP\" ]" || fail "relay $rn: no tcp address in the ready file"
}

# make_node NAME [extra config lines]
make_node() {
  name=$1; shift
  printf 'passphrase of %s\n' "$name" > "$T/$name.pass"
  chmod 600 "$T/$name.pass"
  {
    echo "state_dir = $(npath "$T/$name")"
    echo "passphrase_file = $(npath "$T/$name.pass")"
    echo "kdf_log2_n = 10"
    echo "log_file = $(npath "$T/$name.log")"
    echo "log_level = debug"
    echo "suites = 1"
    echo "relay = tcp:127.0.0.1:$relay_TCP"
    echo "relay = udp:127.0.0.1:$relay_UDP"
    echo "fetch_timeout = 5"
    echo "resend_interval = 10"
    echo "self_check_interval = 3"
    for line in "$@"; do echo "$line"; done
  } > "$T/$name.conf"
  "$NODE" -c "$T/$name.conf" init > "$T/$name.init"
}
start_node() {
  name=$1
  rm -f "$T/$name.ready"
  "$NODE" -c "$T/$name.conf" run --ready-file "$T/$name.ready" &
  eval "PID_$name=$!"
  PIDS="$PIDS $!"
  wait_for 30 test -s "$T/$name.ready" || fail "$name did not start"
}
# The clean stop, through the process id the daemon wrote in its ready file
# (SIGTERM on POSIX, the daemon's stop event on Windows).
stop_node() {
  name=$1
  eval "p=\$PID_$name"
  "$SIGNAL" "$(awk '/^pid /{print $2}' "$T/$name.ready")" stop || fail "cannot signal $name"
  wait "$p" || fail "$name did not stop cleanly"
}
cli() { name=$1; shift; "$NODE" -c "$T/$name.conf" "$@"; }
active_id() { cli "$1" id | awk '$4 == "active" {print $3; exit}'; }
# contact_to FROM TO: TO records the Contact (pqsm1:...) of FROM's active
# key, as an application passes it on. A Contact exists once the relay list
# is in effect (after the first Publish).
contact_to() {
  wait_for 30 sh -c "'$NODE' -c '$T/$1.conf' contact $(active_id "$1") > '$T/$1.contact'" || fail "no Contact of $1"
  grep -q '^pqsm1:' "$T/$1.contact" || fail "Contact of $1: $(cat "$T/$1.contact")"
  cli "$2" add-contact "$(head -n 1 "$T/$1.contact")" > /dev/null || fail "add-contact $1 -> $2"
}

# send_and_check FROM TO TEXT: the data arrives and is acknowledged.
send_and_check() {
  printf '%s' "$3" > "$T/msg"
  cli "$1" send "$(active_id "$2")" "$T/msg" --wait 60 > "$T/send.out" || { cat "$T/send.out"; fail "send $1 -> $2"; }
  contains "$T/send.out" " done " || fail "not acknowledged: $(cat "$T/send.out")"
  cli "$2" receive --wait 30 > "$T/recv.out" 2> "$T/recv.meta" || fail "nothing received by $2"
  [ "$(cat "$T/recv.out")" = "$3" ] || fail "received '$(cat "$T/recv.out")' instead of '$3'"
}

start_relay
case "$SCENARIO" in
tcp)
  make_node alice
  make_node bob
  start_node alice
  start_node bob
  # No relay list for bob: alice cannot send to him.
  printf x > "$T/msg"
  cli alice send "$(active_id bob)" "$T/msg" > "$T/send.out" 2>&1 && fail "sent without a relay list"
  contains "$T/send.out" "Contact" || fail "$(cat "$T/send.out")"
  # Only alice gets bob's Contact; bob learns alice's relay list from the
  # Relay List content that precedes her first message.
  contact_to bob alice
  send_and_check alice bob "hello bob over tcp"
  cli bob relays | grep -q "peer $(active_id alice) .*relays tcp:127.0.0.1:$relay_TCP .*(Relay List sequence" || fail "no Relay List at bob: $(cli bob relays)"
  send_and_check bob alice "hello alice over tcp"
  # Retrieval: batch 0 at connection, later batches on the open connection.
  contains "$T/relay.log" "Retrieve accepted: batch 0" || fail "no retrieval"
  contains "$T/relay.log" "Retrieval Ack of batch [1-9]" || fail "no later batch acknowledged"
  # A large file (several 64 KiB frames of Publish elsewhere; one Data here).
  head -c 300000 /dev/urandom > "$T/big"
  cli alice send "$(active_id bob)" "$T/big" --wait 60 > /dev/null || fail "big send"
  mkdir -p "$T/out"; chmod 700 "$T/out"
  cli bob receive --dir "$T/out" --wait 30 > "$T/files" || fail "big receive"
  cmp "$T/big" "$(head -n 1 "$T/files")" || fail "big file differs"
  contains "$T/relay.log" "tcp 127.0.0.1 type 0x01" || fail "no Sealed Message over tcp"
  # Statuses and peers.
  cli alice peers | grep -q "$(active_id bob)" || fail "peers"
  cli alice relays | grep -q "retrieves tcp:127.0.0.1:$relay_TCP connected" || fail "relays: $(cli alice relays)"
  cli alice status | grep -q "connections [1-9]" || fail "status"
  ;;
udp)
  make_node alice "transport = udp"
  make_node bob "transport = udp"
  start_node alice
  start_node bob
  contact_to bob alice
  send_and_check alice bob "hello bob over udp"
  send_and_check bob alice "an acknowledged reply over udp"
  contains "$T/relay.log" "udp 127.0.0.1 type 0x01" || fail "no Sealed Message over udp"
  # A Fetch never goes over UDP; a message too large for a datagram goes over tcp.
  ! grep -q "udp 127.0.0.1 type 0x0[379]" "$T/relay.log" || fail "Fetch or retrieval over udp"
  head -c 70000 /dev/urandom > "$T/big"
  cli alice send "$(active_id bob)" "$T/big" --wait 60 > /dev/null || fail "big send"
  contains "$T/alice.log" "does not fit in a datagram" || fail "no switch to stream"
  ;;
restart)
  make_node alice
  make_node bob
  start_node alice
  start_node bob
  contact_to bob alice
  send_and_check alice bob "before"
  BOB=$(active_id bob)
  stop_node bob
  # Sent while bob is down; alice restarts in the middle (once cleanly, once killed).
  for i in 1 2 3; do printf 'msg %s' "$i" > "$T/m$i"; cli alice send "$BOB" "$T/m$i" > "$T/job$i"; done
  stop_node alice
  start_node alice
  eval "kill -KILL \$PID_alice"; eval "wait \$PID_alice" || true
  start_node alice
  start_node bob
  mkdir -p "$T/out"; chmod 700 "$T/out"
  for i in 1 2 3; do
    job=$(awk '{print $2}' "$T/job$i")
    wait_for 60 sh -c "'$NODE' -c '$T/alice.conf' job $job | grep -q ' done '" || fail "job $job not done"
  done
  cli bob receive --dir "$T/out" > /dev/null || fail "receive"
  [ "$(ls "$T/out" | grep -vc '\.meta$')" -eq 3 ] || fail "not all received: $(ls "$T/out")"
  for i in 1 2 3; do grep -lqx "msg $i" "$T/out"/* 2>/dev/null || grep -q "msg $i" "$T/out"/* || fail "msg $i missing"; done
  # The receiver restarts: no replay, no duplicate delivery.
  stop_node bob
  start_node bob
  sleep 2
  cli bob receive > /dev/null 2>&1 && fail "duplicate delivery after restart"
  cli bob status | grep -q "inbox 0" || fail "inbox"
  ;;
rotation)
  make_node alice "rotation_interval = 1d"
  make_node bob "rotation_interval = 365d"
  start_node alice
  start_node bob
  contact_to alice bob
  send_and_check bob alice "introduce"
  A0=$(active_id alice)
  advance 86410
  wait_for 60 sh -c "'$NODE' -c '$T/alice.conf' id | grep -q '$A0 rotated'" || fail "no scheduled Rotation"
  A1=$(active_id alice)
  [ "$A1" != "$A0" ] || fail "no successor"
  contains "$T/alice.log" "scheduled Rotation" || fail "log"
  # bob follows the verified successor (Fetch for A0 answers with the Rotation).
  wait_for 60 sh -c "'$NODE' -c '$T/bob.conf' peers | grep -q '$A0 .*rotated -> $A1 (verified)'" || fail "bob does not know the Rotation"
  printf 'to the old id' > "$T/msg"
  cli bob send "$A0" "$T/msg" --wait 60 > "$T/send.out" || fail "send to rotated"
  contains "$T/send.out" "(now $A1)" || fail "not followed: $(cat "$T/send.out")"
  contains "$T/send.out" "followed 1" || fail "not followed"
  cli alice receive --wait 30 > "$T/recv.out" 2> "$T/recv.meta" || fail "not received"
  contains "$T/recv.meta" "to $A1" || fail "not received at the successor"
  # bob recorded alice's relay list for the verified successor.
  cli bob relays | grep -q "peer $A1 .*relays tcp:127.0.0.1:$relay_TCP" || fail "no inherited relay list: $(cli bob relays)"
  cli alice relays | grep -A1 "key $A1" | grep -q "relays tcp:127.0.0.1:$relay_TCP" || fail "successor relays"
  ;;
revocation)
  make_node alice
  make_node bob
  start_node alice
  start_node bob
  contact_to bob alice
  send_and_check alice bob "introduce"
  B0=$(active_id bob)
  cli bob revoke "$B0" > /dev/null || fail "revoke"
  wait_for 60 sh -c "'$NODE' -c '$T/alice.conf' peers | grep -q '$B0 .*status revoked'" || fail "alice does not know the Revocation"
  B1=$(active_id bob)
  [ -n "$B1" ] && [ "$B1" != "$B0" ] || fail "no replacement key"
  # Nothing is sent to a revoked Node Identifier.
  printf x > "$T/msg"
  cli alice send "$B0" "$T/msg" --wait 30 > "$T/send.out" && fail "sent to a revoked key"
  contains "$T/send.out" "revoked" || fail "$(cat "$T/send.out")"
  ;;
exposure)
  make_node alice
  make_node bob
  start_node alice
  start_node bob
  contact_to alice bob
  send_and_check bob alice "introduce"
  A0=$(active_id alice)
  # An attacker with a copy of alice's state and passphrase rotates her key.
  mkdir -p "$T/copy/state"; chmod 700 "$T/copy" "$T/copy/state"
  # (Not the lock, which Windows does not let anyone read while it is held.)
  (cd "$T/alice" && tar cf - --exclude=./lock --exclude=./control.sock .) | (cd "$T/copy/state" && tar xpf -)
  "$ATTACKER" "$T/copy/state" "$T/copy/state/presigned" "$T/alice.pass" "$relay_TCP" > "$T/attack.out" || fail "attack"
  # alice's self-check finds the foreign Rotation: Revocation to relays and peers.
  wait_for 60 grep -q "treated as exposed" "$T/alice.log" || fail "no exposure detected"
  wait_for 30 grep -q "exposure response: sending a Revocation" "$T/alice.log" || fail "no exposure response"
  wait_for 60 sh -c "'$NODE' -c '$T/bob.conf' peers | grep -q '$A0 .*status revoked'" || fail "bob does not know the Revocation"
  cli alice id | grep -q "$A0 revoked,exposed" || fail "alice's own status"
  # bob does not follow the attacker's successor.
  printf x > "$T/msg"
  cli bob send "$A0" "$T/msg" --wait 30 > "$T/send.out" && fail "sent to the exposed key"
  true
  ;;
relays)
  # bob moves from relay to relay2: published there first, then the list
  # takes effect and goes to alice in a Relay List; alice sends there;
  # bob keeps retrieving at relay until 30 days after his last Publish.
  start_relay relay2
  make_node alice
  make_node bob
  start_node alice
  start_node bob
  contact_to bob alice
  send_and_check alice bob "at relay"
  B=$(active_id bob)
  cli bob set-relays "$B" "tcp:127.0.0.1:$relay2_TCP" > "$T/set.out" || fail "set-relays"
  wait_for 30 sh -c "'$NODE' -c '$T/bob.conf' relays | grep -qx '  relays tcp:127.0.0.1:$relay2_TCP'" || fail "list not in effect: $(cli bob relays)"
  wait_for 30 grep -q "tcp 127.0.0.1 type 0x02 " "$T/relay2.log" || fail "no Publish at relay2"
  wait_for 30 sh -c "'$NODE' -c '$T/alice.conf' relays | grep -q 'peer $B .*relays tcp:127.0.0.1:$relay2_TCP '" || fail "alice has no new list: $(cli alice relays)"
  send_and_check alice bob "at relay2"
  contains "$T/send.out" "via tcp:127.0.0.1:$relay2_TCP" || fail "not sent via relay2: $(cat "$T/send.out")"
  contains "$T/relay2.log" "tcp 127.0.0.1 type 0x01" || fail "no Sealed Message at relay2"
  # A sender holding the old list still reaches bob at relay: bob retrieves there.
  cli bob relays | grep -q "retrieves tcp:127.0.0.1:$relay_TCP connected" || fail "not retrieving at the removed relay: $(cli bob relays)"
  # 30 days after the last Publish at relay, and one retrieval after that.
  advance $((30 * 86400 + 60))
  wait_for 90 grep -q "no longer retrieved" "$T/bob.log" || fail "removed relay still retrieved: $(cli bob relays)"
  if cli bob relays | grep -q "retrieves tcp:127.0.0.1:$relay_TCP"; then fail "still listed"; fi
  send_and_check alice bob "after 30 days"
  ;;
limit)
  # bob accepts one new peer per 60 s: carol's messages are over the limit;
  # the batch is not acknowledged and is retrieved again on a new connection.
  make_node alice
  make_node bob "max_new_peers = 1" "new_peer_window = 60"
  make_node carol
  start_node alice
  start_node bob
  start_node carol
  contact_to bob alice
  contact_to bob carol
  send_and_check alice bob "first new peer"
  printf 'second new peer' > "$T/msg"
  cli carol send "$(active_id bob)" "$T/msg" > "$T/job" || fail "send"
  wait_for 60 grep -q "not acknowledged" "$T/bob.log" || fail "no unacknowledged batch"
  advance 61
  job=$(awk '{print $2}' "$T/job")
  wait_for 90 sh -c "'$NODE' -c '$T/carol.conf' job $job | grep -q ' done '" || fail "carol's job not done"
  cli bob receive --wait 30 > "$T/recv.out" 2> /dev/null || fail "nothing received"
  [ "$(cat "$T/recv.out")" = "second new peer" ] || fail "received $(cat "$T/recv.out")"
  ;;
*)
  fail "unknown scenario $SCENARIO"
  ;;
esac
echo "PASS: $SCENARIO"
