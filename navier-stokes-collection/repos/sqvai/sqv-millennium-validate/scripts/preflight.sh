#!/usr/bin/env bash
set -u
source "$(dirname "$0")/common.sh"
failed=0
check() {
  if command -v "$1" >/dev/null 2>&1; then
    printf 'OK      %-14s %s\n' "$1" "$(command -v "$1")"
  else
    printf 'MISSING %-14s\n' "$1"
    failed=1
  fi
}
check git
check cargo
check rustc
check elan
check lean
check lake
check sha256sum
printf '\nV2 only:\n'
check landrun
check lean4export
check nanoda_bin
exit "$failed"
