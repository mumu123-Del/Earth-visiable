#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/common.sh"
[[ -x "$AUDIT_BIN" ]] || cargo build --release --manifest-path "$REPO_ROOT/Cargo.toml"
require_bin landrun
require_bin lean4export
require_bin nanoda_bin
"$AUDIT_BIN" run-command "$RECEIPT_DIR" NS26-V2-COMPARATOR "$UPSTREAM_DIR" lake exe comparator "$NAVIER_COMPARATOR"
