#!/bin/sh
# Computational proofs of PQSM with CryptoVerif 2.13 (Docker image pqsm-cryptoverif).
#   ./run.sh           build the image, generate the models from src/, run CryptoVerif
#                      on every .ocv/.cv file, and fail unless every query is proved
#   ./run.sh FILE...   only these model files
# Inside the container (PQSM_CV_IN_DOCKER set) it runs the steps directly.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)

if [ -z "${PQSM_CV_IN_DOCKER:-}" ]; then
  docker build -q -t pqsm-cryptoverif "$HERE" >/dev/null
  exec docker run --rm -e PQSM_CV_IN_DOCKER=1 -v "$HERE":/work -w /work pqsm-cryptoverif ./run.sh "$@"
fi

cd "$HERE"
echo "$(cryptoverif -help 2>&1 | head -1 | cut -c1-16)"

# 1. Generate the models: one per (template, signature variant).
gen() { # template sigfile output
  m4 -P -I src -DSIG="$2" "src/$1" > "$3"
}
for v in s1 s2_mldsa s2_ed25519; do
  gen pqsm_auth.m4.ocv "sig_$v.m4" "pqsm_auth_$v.ocv"
  gen pqsm_conf.m4.ocv "sig_$v.m4" "pqsm_conf_$v.ocv"
done

# Sanity models (directory sanity/), which must NOT be proved: reachability of
# every event used in a correspondence, and removal of each freshness condition.
mkdir -p sanity
for v in s1 s2_mldsa s2_ed25519; do
  for e in AcceptH PrekeyOkH RelayAcceptH AcceptRevocationH AcceptRotationH SuccessorOkH; do
    m4 -P -I src -DSIG="sig_$v.m4" -DREACH="$e" src/pqsm_auth.m4.ocv > "sanity/reach_${e}_$v.ocv"
  done
done
for d in NO_IK_FRESH NO_PK_FRESH NO_EXCLUDE NO_SAMELEN; do
  m4 -P -I src -DSIG=sig_s1.m4 -D"$d" src/pqsm_conf.m4.ocv > "sanity/conf_${d}_s1.ocv"
done

# 2. Run CryptoVerif on every model.
mkdir -p logs
if [ "$#" -gt 0 ]; then FILES="$*"; else FILES=$(ls ./*.ocv ./*.cv 2>/dev/null || true); fi
fail=0
for f in $FILES; do
  f=$(basename "$f")
  log="logs/${f%.*}.log"
  start=$(date +%s)
  if cryptoverif "$f" > "$log" 2>&1 && grep -q '^All queries proved\.$' "$log"; then
    status=PROVED
  else
    status=FAILED; fail=1
  fi
  echo "=== $f: $status ($(( $(date +%s) - start ))s, log in $log)"
  grep -E '^RESULT (Proved|Could not)' "$log" | sed 's/^/    /' || true
  grep -E 'remain unproved|^Error' "$log" | sed 's/^/    /' || true
done

# 3. Sanity models: each must leave its query unproved, without any error.
if [ "$#" -eq 0 ]; then
  mkdir -p logs/sanity
  for f in sanity/*.ocv; do
    log="logs/$f"; log="${log%.ocv}.log"
    cryptoverif "$f" > "$log" 2>&1 || true
    if grep -q '^Error' "$log"; then st="ERROR (bad sanity model)"; fail=1
    elif grep -q '^All queries proved\.$' "$log"; then st="PROVED (sanity check FAILED)"; fail=1
    elif case "$f" in */reach_*) grep -q '^RESULT Could not prove .*==> false' "$log";; *) grep -q '^RESULT Could not prove bit secrecy of b' "$log";; esac
    then st="not proved, as expected"
    else st="UNEXPECTED OUTPUT"; fail=1
    fi
    echo "=== $f: $st"
  done
fi

[ "$fail" -eq 0 ] && echo "=== all queries of all models proved" || { echo "=== SOME PROOFS FAILED"; exit 1; }
