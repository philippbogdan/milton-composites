#!/bin/sh
# One command: recompute every number in paper.tex that a reader can recompute.
# Needs uv (https://docs.astral.sh/uv/). Caches stay inside this folder.
set -e
cd "$(dirname "$0")/.."
export UV_CACHE_DIR="$PWD/.uv-cache"
export TMPDIR="$PWD/scratch"
mkdir -p "$TMPDIR"
exec uv run --quiet --no-project --python 3.12 --with sympy==1.13.3 python checks/check.py
