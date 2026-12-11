#!/bin/sh
# Puts the programs of a build in a directory ready to archive and publish:
#   ci/package.sh NAME PROGRAM_DIR OUT_DIR
# gives OUT_DIR/NAME/ with pqsm-node, pqsm-relay (.exe on Windows; symbols
# stripped), examples/*.conf, README.md and LICENSE.md.
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd)
NAME=$1
BIN=$2
OUT=$3
EXE=""
[ -f "$BIN/pqsm-node.exe" ] && EXE=.exe
STAGE="$OUT/$NAME"
rm -rf "$STAGE"
mkdir -p "$STAGE/examples"
for p in pqsm-node pqsm-relay; do
  cp "$BIN/$p$EXE" "$STAGE/"
  if command -v "${STRIP:-strip}" > /dev/null 2>&1; then "${STRIP:-strip}" "$STAGE/$p$EXE"; fi
done
cp "$HERE"/examples/*.conf "$STAGE/examples/"
cp "$HERE/README.md" "$STAGE/README.md"
cp "$HERE/../LICENSE.md" "$STAGE/LICENSE.md"
echo "packaged $STAGE"
