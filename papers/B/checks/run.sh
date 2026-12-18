#!/usr/bin/env bash
# Every check of TABLE.md, one line per item, exits 1 if any fails. Usage: ./run.sh [ITEM ...]
# Needs uv (https://docs.astral.sh/uv/). The environment, caches and temporary files stay inside this folder.
set -euo pipefail
source "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/env.sh"
cd "$CHECKS"
exec uv run --locked --quiet python -W ignore run.py "$@"
