#!/bin/sh
# Recompute every printed number of paper.tex and test its lemmas. Run from the folder of paper.tex:
#   checks/run.sh            all checks          checks/run.sh P5 O.3   only those identifiers
# Exit status 0 if every check passes, 1 otherwise.
set -e
cd "$(dirname "$0")"
export UV_CACHE_DIR="$PWD/.uv-cache" UV_PYTHON_INSTALL_DIR="$PWD/.uv-python" TMPDIR="$PWD/.tmp"
mkdir -p "$TMPDIR"
[ -x .venv/bin/python ] || uv venv --quiet --python 3.12 .venv
uv pip sync --quiet --python .venv/bin/python requirements.txt
exec .venv/bin/python -B py/main.py "$@"
