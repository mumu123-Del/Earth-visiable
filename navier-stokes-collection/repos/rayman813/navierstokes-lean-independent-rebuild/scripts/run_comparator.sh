#!/bin/bash
export PATH="$HOME/bin:$HOME/.elan/bin:$PATH"
export XDG_RUNTIME_DIR=/run/user/1000 DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1000/bus
run_cmp () { # $1 = workspace dir, $2 = label
  local ws="$1" label="$2" cfg
  for cfg in NavierStokes Euler; do
    echo "CMP_${label}_${cfg}_START $(date -u +%FT%TZ)" >> "$HOME/timeline.txt"
    systemd-run --user --pipe --wait --collect --property=RestrictAddressFamilies=~AF_UNIX \
      -E PATH="$PATH" --working-directory "$ws" -- \
      bash -c "lake exe comparator ComparatorChallenges/${cfg}.json" > "$HOME/cmp_${label}_${cfg}.log" 2>&1
    echo "CMP_${label}_${cfg}_EXIT=$? $(date -u +%FT%TZ)" >> "$HOME/timeline.txt"
  done
}
# Phase A: pre-built workspace (fast).
cd "$HOME/nse" || exit 1
echo "=== axioms reported during build ===" > "$HOME/axioms.txt"
grep -h "depends on axioms" "$HOME/build.log" >> "$HOME/axioms.txt"
run_cmp "$HOME/nse" prebuilt
# Phase B: fresh clone; Comparator compiles the Solution inside the sandbox.
cd "$HOME" && rm -rf nse2 && git clone --quiet --depth 1 https://github.com/openai/NavierStokesAndEuler.git nse2 && cd nse2 || exit 1
git rev-parse HEAD > "$HOME/commit2.txt"
echo "CACHE2_START $(date -u +%FT%TZ)" >> "$HOME/timeline.txt"
lake exe cache get > "$HOME/cache2.log" 2>&1
echo "CACHE2_EXIT=$? $(date -u +%FT%TZ)" >> "$HOME/timeline.txt"
run_cmp "$HOME/nse2" fresh
echo "ALL_DONE $(date -u +%FT%TZ)" >> "$HOME/timeline.txt"
