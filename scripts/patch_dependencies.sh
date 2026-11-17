#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."
dependency="$PWD/.lake/packages/cslib-frontier"
patch_file="$PWD/patches/cslib-frontier-lean436.patch"

# The pinned upstream uses the rc2 signature; Mathlib 4.36.0 takes the base explicitly.
# Keep the compatibility change tracked, idempotent, and checked before applying it.
if git -C "$dependency" apply --reverse --check "$patch_file" 2>/dev/null; then
  exit 0
fi
git -C "$dependency" apply --check "$patch_file"
git -C "$dependency" apply "$patch_file"
