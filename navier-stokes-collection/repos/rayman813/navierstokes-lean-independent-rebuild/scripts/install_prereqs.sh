#!/bin/bash
# Installs the Comparator prerequisites on the build box (as the ubuntu user).
set -x
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:/usr/local/go/bin:$HOME/bin:$PATH"
mkdir -p "$HOME/bin"; cd "$HOME"
echo "PREREQS_START $(date -u +%FT%TZ)" >> "$HOME/timeline.txt"
# Go toolchain for landrun
curl -sSL https://go.dev/dl/go1.23.4.linux-amd64.tar.gz -o go.tgz && sudo tar -C /usr/local -xzf go.tgz && rm -f go.tgz
go version
# landrun, from main branch source per Comparator README
git clone --depth 1 https://github.com/Zouuup/landrun.git
( cd landrun && ( go build -o "$HOME/bin/landrun" ./cmd/landrun || go build -o "$HOME/bin/landrun" . ) )
"$HOME/bin/landrun" --help 2>&1 | head -n 3
# nanoda independent kernel
git clone --depth 1 https://github.com/ammkrn/nanoda_lib.git
( cd nanoda_lib && cargo build --release -j6 && cp target/release/nanoda_bin "$HOME/bin/" )
# lean4export at the exact rev pinned in the project's manifest
REV=$(python3 -c 'import json;m=json.load(open("nse/lake-manifest.json"));print([p for p in m["packages"] if p["name"]=="lean4export"][0]["rev"])')
echo "lean4export rev $REV"
git clone https://github.com/leanprover/lean4export.git
( cd lean4export && git checkout -q "$REV" && cat lean-toolchain && lake build && cp .lake/build/bin/lean4export "$HOME/bin/" )
ls -la "$HOME/bin"
echo "PREREQS_EXIT=$? $(date -u +%FT%TZ)" >> "$HOME/timeline.txt"
