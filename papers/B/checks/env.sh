# Sourced by run.sh and search/run.sh: every environment, cache and temporary file stays inside checks/.
CHECKS="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export UV_PROJECT_ENVIRONMENT="$CHECKS/.venv"
export UV_CACHE_DIR="$CHECKS/.cache/uv"
export UV_PYTHON_INSTALL_DIR="$CHECKS/.cache/python"
export XDG_CACHE_HOME="$CHECKS/.cache"
export TMPDIR="$CHECKS/.cache/tmp"
export PYTHONDONTWRITEBYTECODE=1
export MPLCONFIGDIR="$CHECKS/.cache/mpl"
mkdir -p "$TMPDIR"
