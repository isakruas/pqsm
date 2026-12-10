#!/bin/sh
# Runs the TCP demo: one relay process and two node processes on localhost,
# for suites 0x01 and 0x02. Usage: run_tcp_demo.sh <path-to-ecdp_tcp>
set -eu
BIN=${1:?path to ecdp_tcp}
DIR=$(mktemp -d)
PORT=$((20000 + $$ % 20000))
cleanup() { [ -n "${RELAY:-}" ] && kill "$RELAY" 2>/dev/null || true; rm -rf "$DIR"; }
trap cleanup EXIT INT TERM
"$BIN" relay "$PORT" > "$DIR/relay.log" 2>&1 &
RELAY=$!
for SUITE in 1 2; do
  rm -f "$DIR/bob.id"
  "$BIN" bob "$PORT" "$SUITE" "$DIR/bob.id" > "$DIR/bob.log" 2>&1 &
  BOB=$!
  i=0; while [ ! -s "$DIR/bob.id" ]; do i=$((i+1)); [ $i -gt 300 ] && { echo "bob did not start"; cat "$DIR/bob.log"; exit 1; }; sleep 0.1; done
  "$BIN" alice "$PORT" "$SUITE" "$(cat "$DIR/bob.id")" > "$DIR/alice.log" 2>&1 || { cat "$DIR/alice.log" "$DIR/bob.log" "$DIR/relay.log"; exit 1; }
  wait "$BOB" || { cat "$DIR/bob.log" "$DIR/relay.log"; exit 1; }
  echo "--- suite 0x0$SUITE"; cat "$DIR/alice.log" "$DIR/bob.log"
done
echo "--- relay log"; cat "$DIR/relay.log"
echo "TCP demo: OK"
