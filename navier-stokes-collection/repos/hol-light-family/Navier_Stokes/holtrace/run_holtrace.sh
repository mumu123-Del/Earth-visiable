#!/bin/bash
# Re-check the development with HOLTrace (https://holtrace.cr.yp.to/): trace it, verify the trace with
# HOLTrace's C checker, and replay it through HOL Light's kernel.  See holtrace/README.md.
#
# usage (from the repository root):   holtrace/run_holtrace.sh HOL_LIGHT_DIR WORK_DIR
#   HOL_LIGHT_DIR  a built HOL Light checkout (it must contain ocaml-hol); it is NOT modified
#   WORK_DIR       a new directory for HOLTrace, two HOLTrace copies of HOL Light, the trace and the logs
# Resources on our machine: tracing 13.5 h and 89 GiB; C check 90 s and 32 GiB; kernel replay 6.1 h and 47 GiB;
# the trace (not pruned) takes about 4.6 GB of disk.
set -e
[ $# -eq 2 ] || { echo "usage: $0 HOL_LIGHT_DIR WORK_DIR" >&2; exit 2; }
REPO=$(pwd); [ -f "$REPO/make.ml" ] && [ -d "$REPO/src" ] || { echo "run this from the repository root" >&2; exit 2; }
HOL=$(cd "$1" && pwd); mkdir -p "$2"; WORK=$(cd "$2" && pwd)
V=20250714
HT="$WORK/holtrace-$V"; HLT="$WORK/hol-light-trace"; HLR="$WORK/hol-light-replay"; TRACE="$WORK/navier_stokes.50"

echo "== 1. HOLTrace $V"
cd "$WORK"
[ -f "holtrace-$V.tar.gz" ] || curl -sSLO "https://holtrace.cr.yp.to/holtrace-$V.tar.gz"
[ -d "$HT" ] || tar -xzf "holtrace-$V.tar.gz"
(cd "$HT" && make holtrace-verify)

echo "== 2. two HOLTrace copies of HOL Light (the original is left alone)"
# For tracing: HOLTrace with its hashtt patch, which speeds up tracing by changing the kernel.
rsync -a --exclude .git --exclude 'hol-*.ckpt' "$HOL"/ "$HLT"/
(cd "$HT" && python3 install-worker install+hashtt "$HLT")
# For the replay: HOLTrace's plain install, which leaves the kernel files unchanged.
rsync -a --exclude .git --exclude 'hol-*.ckpt' "$HOL"/ "$HLR"/
(cd "$HT" && python3 install-worker install "$HLR")
OV=$(ocaml -vnum 2>/dev/null || ocaml -version | sed 's/.* //')
if [ "$(printf '%s\n' "$OV" 5.2 | sort -V | head -1)" != "5.2" ]; then
  echo "   OCaml $OV < 5.2: adding the Dynarray shim to holtrace.ml"
  for H in "$HLT" "$HLR"; do
    cat "$REPO/holtrace/dynarray_shim.ml" "$H/holtrace.ml" > "$H/holtrace.ml.new" && mv "$H/holtrace.ml.new" "$H/holtrace.ml"
  done
fi

# run_hol COPY: HOLLIGHT_USE_MODULE must NOT be set, so that the copy's sources (with HOLTrace) are loaded
# instead of the precompiled library.
run_hol () { env -u HOLLIGHT_USE_MODULE HOLLIGHT_DIR="$1" "$1/ocaml-hol" -init "$1/hol.ml" -I "$1"; }

[ -n "$SETUP_ONLY" ] && { echo "setup done (SETUP_ONLY is set)"; exit 0; }

echo "== 3. trace (hol.ml, Multivariate, the development) -> $TRACE"
cd "$REPO"; rm -f "$TRACE"
HOLTRACE_SAVE="$TRACE" run_hol "$HLT" < holtrace/trace.ml > "$WORK/trace.log" 2>&1
grep -a "LIBRARY_DONE\|DEVELOPMENT_DONE\|THEOREMS_LISTED\|NAMES_FAILED\|AXIOMS_COUNT\|TRACE_DONE" "$WORK/trace.log" || true

echo "== 4. HOLTrace's C checker"
"$HT/holtrace-verify" < "$TRACE"

echo "== 5. replay through HOL Light's kernel (the plain copy), against the readable statement files"
NS_TRACE="$TRACE" run_hol "$HLR" < holtrace/replay.ml > "$WORK/replay.log" 2>&1
grep -a "RESTORED\|NAME_COMPARE\|NAME_DIFFERENT\|^AXIOM \|REPLAY_DONE" "$WORK/replay.log" || true
