#!/usr/bin/env bash
# Run from the frozen upstream checkout after copying the supplied modules.
# Run as an unprivileged Linux user with the documented Comparator tools.
set -eu
case_name="${1:-positive}"
case "$case_name" in positive|weaker|unproved) ;; *) echo 'Unknown control' >&2; exit 2 ;; esac
: "${COMPARATOR_LANDRUN:?Set path to landrun}"
: "${COMPARATOR_LEAN4EXPORT:?Set path to lean4export}"
: "${COMPARATOR_NANODA:?Set path to nanoda_bin}"
systemd-run --property=RestrictAddressFamilies=~AF_UNIX --user --wait --pipe \
  -E PATH -E COMPARATOR_LANDRUN -E COMPARATOR_LEAN4EXPORT -E COMPARATOR_NANODA \
  --working-directory "$PWD" -- \
  lake env .lake/packages/Comparator/.lake/build/bin/comparator "verification-inputs/$case_name.json"
