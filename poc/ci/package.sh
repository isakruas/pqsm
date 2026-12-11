#!/bin/sh
# SPDX-FileCopyrightText: 2026 Isak Ruas
# SPDX-License-Identifier: AGPL-3.0-only
# Puts the programs of a build in a directory ready to archive and publish:
#   ci/package.sh NAME PROGRAM_DIR OUT_DIR
# gives OUT_DIR/NAME/ with pqsm-node, pqsm-relay (.exe on Windows; symbols
# stripped), examples/*.conf, README.md, LICENSE (GNU AGPL 3.0), NOTICE,
# BORINGSSL_COMMIT and licenses/BoringSSL-LICENSE (Apache 2.0: BoringSSL is
# linked into the programs). BoringSSL's source is looked for next to
# PROGRAM_DIR, where ci/build-native.sh puts it, or at $BORINGSSL_SRC.
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd)
NAME=$1
BIN=$2
OUT=$3
EXE=""
[ -f "$BIN/pqsm-node.exe" ] && EXE=.exe
BSSL_SRC=${BORINGSSL_SRC:-$BIN/../boringssl-src}
if [ ! -f "$BSSL_SRC/LICENSE" ]; then
  echo "package.sh: no BoringSSL license at $BSSL_SRC/LICENSE (set BORINGSSL_SRC)" >&2
  exit 1
fi
STAGE="$OUT/$NAME"
rm -rf "$STAGE"
mkdir -p "$STAGE/examples" "$STAGE/licenses"
for p in pqsm-node pqsm-relay; do
  cp "$BIN/$p$EXE" "$STAGE/"
  if command -v "${STRIP:-strip}" > /dev/null 2>&1; then "${STRIP:-strip}" "$STAGE/$p$EXE"; fi
done
cp "$HERE"/examples/*.conf "$STAGE/examples/"
cp "$HERE/README.md" "$STAGE/README.md"
cp "$HERE/LICENSE" "$HERE/NOTICE" "$HERE/BORINGSSL_COMMIT" "$STAGE/"
cp "$BSSL_SRC/LICENSE" "$STAGE/licenses/BoringSSL-LICENSE"
echo "packaged $STAGE"
