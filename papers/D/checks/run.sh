#!/bin/sh
# One command that recomputes every printed number. Needs uv (https://docs.astral.sh/uv/) or a Python with sympy and numpy.
set -e
cd "$(dirname "$0")/.."
if command -v uv >/dev/null 2>&1; then
  exec uv run --quiet --no-project --python 3.12 --with sympy==1.14.0 --with numpy==2.5.5 python checks/check.py
else
  exec python3 checks/check.py
fi
