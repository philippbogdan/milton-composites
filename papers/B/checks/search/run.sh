#!/usr/bin/env bash
# The adversarial search of Part 2, separate from ../run.sh. Usage: search/run.sh [minutes_per_case] [workers]
# (whole minutes).
# In order: search.py (phase 1 seeds, phase 2 transfers between b, phase 3 deeper trees), search.py again in
# deepen mode (more phase 3), rate.py (the best trees carried along b = 1e-2 ... 1e-5, kept where better),
# make_witness.py (exact rational witnesses for item 59 of ../run.sh). Writes search/results/ and ../witnesses.json.
# With the defaults (4 minutes, 5 workers) about 75 minutes of wall time on 5 cores.
set -euo pipefail
source "$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)/env.sh"
cd "$CHECKS"
uv sync --quiet --locked
M="${1:-4}"; W="${2:-5}"
uv run python -W ignore search/search.py search/results "$M" "$W" | tee search/search.log
uv run python -W ignore search/search.py search/results "$((M + 1))" "$W" deepen | tee search/deepen2.log
uv run python -W ignore search/rate.py search/results | tee search/rate.log
uv run python -W ignore -c "import sys; sys.path.insert(0, 'search'); import search; search.write_summary('search/results')" | tee search/summary.log
uv run python -W ignore search/make_witness.py search/results | tee search/witness.log
