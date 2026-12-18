#!/bin/sh
# Runs every check. Needs only uv (https://docs.astral.sh/uv/). Exit status is nonzero if any check fails.
set -e
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
exec uv run --frozen --quiet python run.py "$@"
