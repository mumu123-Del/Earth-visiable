#!/bin/bash
# Bootstrap for one-off independent rebuild of openai/NavierStokesAndEuler.
exec > /var/log/lean-bootstrap.log 2>&1
set -x
# Safety: never run longer than 24h (instance shutdown behavior = terminate).
shutdown -h +1440
export DEBIAN_FRONTEND=noninteractive
apt-get update -y
apt-get install -y git curl unzip zstd build-essential pkg-config libssl-dev
snap list amazon-ssm-agent >/dev/null 2>&1 || snap install amazon-ssm-agent --classic

sudo -iu ubuntu bash <<'EOS'
set -x
cd "$HOME"
echo "BOOT $(date -u +%FT%TZ)" >> timeline.txt

# Rust + nanoda (independent Lean kernel) in the background; needed later for Comparator.
( curl -sSf https://sh.rustup.rs | sh -s -- -y --no-modify-path >/dev/null 2>&1 \
  && "$HOME/.cargo/bin/cargo" install nanoda_bin ; echo "NANODA_EXIT=$? $(date -u +%FT%TZ)" >> "$HOME/timeline.txt" ) > nanoda.log 2>&1 &

# Lean toolchain manager, pinned toolchain comes from the repo's lean-toolchain file.
curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --no-modify-path --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"

git clone --depth 1 https://github.com/openai/NavierStokesAndEuler.git nse
cd nse
git rev-parse HEAD > "$HOME/commit.txt"
lean --version > "$HOME/lean-version.txt" 2>&1

echo "START_CACHE $(date -u +%FT%TZ)" >> "$HOME/timeline.txt"
lake exe cache get > "$HOME/cache.log" 2>&1
echo "CACHE_EXIT=$? $(date -u +%FT%TZ)" >> "$HOME/timeline.txt"

echo "START_BUILD $(date -u +%FT%TZ)" >> "$HOME/timeline.txt"
lake build -j28 > "$HOME/build.log" 2>&1
echo "BUILD_EXIT=$? $(date -u +%FT%TZ)" >> "$HOME/timeline.txt"
EOS
