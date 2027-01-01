#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/common.sh"
require_bin git
require_bin cargo

if [[ ! -x "$AUDIT_BIN" ]]; then
  cargo build --release --manifest-path "$REPO_ROOT/Cargo.toml"
fi

if [[ ! -d "$UPSTREAM_DIR/.git" ]]; then
  mkdir -p "$(dirname "$UPSTREAM_DIR")"
  git clone "$UPSTREAM_URL" "$UPSTREAM_DIR"
fi

git -C "$UPSTREAM_DIR" fetch --all --tags --prune
# UPSTREAM_REF deliberately defaults to main until an operator records an immutable SHA.
git -C "$UPSTREAM_DIR" checkout "$UPSTREAM_REF"

mkdir -p "$UPSTREAM_DIR/.git/info"
grep -qxF ".lake" "$UPSTREAM_DIR/.git/info/exclude" 2>/dev/null || echo ".lake" >> "$UPSTREAM_DIR/.git/info/exclude"
grep -qxF "SQV_*.lean" "$UPSTREAM_DIR/.git/info/exclude" 2>/dev/null || echo "SQV_*.lean" >> "$UPSTREAM_DIR/.git/info/exclude"

echo "upstream_sha=$(git -C "$UPSTREAM_DIR" rev-parse HEAD)"
echo "IMPORTANT: copy this SHA into config/upstream.env as UPSTREAM_REF before a qualification run."

