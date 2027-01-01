#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# shellcheck disable=SC1091
source "$REPO_ROOT/config/upstream.env"
AUDIT_BIN="${AUDIT_BIN:-$REPO_ROOT/target/release/millennium-audit}"
UPSTREAM_DIR="${UPSTREAM_DIR:-$REPO_ROOT/upstream/NavierStokesAndEuler}"
RECEIPT_DIR="${RECEIPT_DIR:-$REPO_ROOT/receipts}"
EVIDENCE_DIR="${EVIDENCE_DIR:-$REPO_ROOT/evidence}"

require_bin() { command -v "$1" >/dev/null 2>&1 || { echo "missing required command: $1" >&2; exit 2; }; }
