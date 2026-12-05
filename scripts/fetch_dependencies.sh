#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."
export LAKE_CACHE_DIR="${LAKE_CACHE_DIR:-$PWD/.lake/cache}"
mkdir -p "$LAKE_CACHE_DIR"

case "${1:-}" in
  ""|--packages-only)
    # Lake materializes dependencies from lake-manifest.json without updating pins.
    lake exe cache get
    if [[ "${1:-}" == --packages-only ]]; then
      exit 0
    fi
    ;;
  --cslib-cache-only)
    ;;
  *)
    printf 'Usage: %s [--packages-only | --cslib-cache-only]\n' "$0" >&2
    exit 2
    ;;
esac

# A proof cache is optional. Only use artifacts for the project's exact toolchain.
for service in cslib-mit cslib-gcs; do
  if LAKE_CONFIG="$PWD/scripts/lake-cache.toml" timeout --kill-after=5s 60s \
      lake --quiet cache get --service="$service" --package=cslib-frontier \
        --repo=cslib-community/complexitylib --max-revs=20 \
        --toolchain="$(cat lean-toolchain)" \
        > "$LAKE_CACHE_DIR/$service.log" 2>&1; then
    printf 'Restored CSLib proof cache from %s.\n' "$service"
    exit 0
  fi
done

printf 'No matching CSLib proof cache; lake build will compile the pinned sources.\n'
