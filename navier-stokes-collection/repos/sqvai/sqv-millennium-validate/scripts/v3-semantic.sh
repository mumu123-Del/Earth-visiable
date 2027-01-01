#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/common.sh"
[[ -x "$AUDIT_BIN" ]] || cargo build --release --manifest-path "$REPO_ROOT/Cargo.toml"
mkdir -p "$EVIDENCE_DIR/NS26-V3-CLAY-BRIDGE"

CLAY_BRIDGE_DIR="$REPO_ROOT/specs/clay_bridge"

# Export LEAN_PATH with upstream Lake modules plus clay_bridge
UPSTREAM_LEAN_PATH="$(cd "$UPSTREAM_DIR" && lake env env | grep LEAN_PATH | cut -d= -f2-)"
export LEAN_PATH="$UPSTREAM_LEAN_PATH:$CLAY_BRIDGE_DIR"

# Pre-compile independent Clay spec to .olean
(cd "$CLAY_BRIDGE_DIR" && lean -o SQVClaySpec.olean SQVClaySpec.lean)

# Run semantic bridge proof verification and record receipt
"$AUDIT_BIN" run-command "$RECEIPT_DIR" NS26-V3-CLAY-BRIDGE "$REPO_ROOT" lean specs/clay_bridge/OpenAIToClayBridge.lean

# Verify root theorem axioms
"$AUDIT_BIN" verify-axioms "$EVIDENCE_DIR/NS26-V3-CLAY-BRIDGE/stdout.log" \
  "SQV.ClayBridge.clay_alternative_c_proven" \
  "SQV.ClayBridge.clay_alternative_d_proven"
