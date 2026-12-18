#!/usr/bin/env bash
# Compile the Lean proofs, print each statement with the axioms its proof rests on,
# then replay every proof in Lean's kernel.
#
#   ./check.sh
#
# Needs git, curl and unzip. Everything it downloads stays in this folder.
# On a small machine, LEAN_NUM_THREADS=2 ./check.sh keeps the build to two processes.
set -euo pipefail
cd "$(dirname "$0")"

LEAN_VERSION=4.36.0
LEAN_COMMIT=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
AXIOMS='[propext, Classical.choice, Quot.sound]'

say() { printf '\n== %s\n' "$*"; }
have() { command -v "$1" >/dev/null 2>&1; }
pinned() { have lake && [ "$(lean --githash 2>/dev/null)" = "$LEAN_COMMIT" ]; }

# 1. Lean $LEAN_VERSION: the one on PATH if it is that release, else the official build.
if ! pinned; then
  case "$(uname -s)-$(uname -m)" in
    Linux-x86_64)  plat=linux          sum=92a996be487b48e1c2f2985be6b150490475c94d02f5a5e26665a9dab780902a ;;
    Linux-aarch64) plat=linux_aarch64  sum=3f738f79418929e215b69661c7cc34dba193ee1db648cb9b5020efbd9118bab6 ;;
    Darwin-arm64)  plat=darwin_aarch64 sum=35ea8a8eba3d014feb16414610454322f6aad7679f8f0d9f09fb63754bb16e39 ;;
    Darwin-x86_64) plat=darwin         sum=39d519550cc574ff8814f5a7d3da9bcc8fd8e27c37ac79ef75a23b66b18fa5e2 ;;
    *) echo "no official Lean build for $(uname -s) $(uname -m): put Lean $LEAN_VERSION on PATH" >&2; exit 2 ;;
  esac
  name=lean-$LEAN_VERSION-$plat
  if [ ! -x ".toolchain/$name/bin/lake" ]; then
    say "Lean $LEAN_VERSION ($plat), from github.com/leanprover/lean4"
    mkdir -p .toolchain
    curl -fL -sS -o ".toolchain/$name.zip" \
      "https://github.com/leanprover/lean4/releases/download/v$LEAN_VERSION/$name.zip"
    if have sha256sum; then got=$(sha256sum ".toolchain/$name.zip"); else got=$(shasum -a 256 ".toolchain/$name.zip"); fi
    [ "${got%% *}" = "$sum" ] || { echo "checksum of $name.zip differs from the pinned one" >&2; exit 2; }
    unzip -q -o ".toolchain/$name.zip" -d .toolchain
    rm ".toolchain/$name.zip"
  fi
  PATH="$PWD/.toolchain/$name/bin:$PATH"
  pinned || { echo ".toolchain/$name is not Lean $LEAN_COMMIT" >&2; exit 2; }
fi
say "$(lean --version)"

# 2. Mathlib at the commit of lake-manifest.json, with its compiled objects.
#    The downloaded archives stay in this folder too, unless MATHLIB_CACHE_DIR already says otherwise.
say "Mathlib"
export MATHLIB_CACHE_DIR="${MATHLIB_CACHE_DIR:-$PWD/.lake/mathlib-cache}"
lake exe cache get

# 3. Every module under Milton/, from source.
say "Compiling Milton"
lake build

# 4. Each statement as Lean prints it, the theorem that proves it, and the axioms the proof rests on:
#    the fourteen answers, three further theorems, and eight theorems of Milton/Further.
say "Statements and axioms"
show() { echo "#print Milton.$2"; echo "#check Milton.$1"; echo "#print axioms Milton.$1"; }
thm() { echo "#check Milton.$1"; echo "#print axioms Milton.$1"; }
{
  echo 'import Milton'
  for n in 1 2 3 4 5 6 7 8 9 10 11 12 13 14; do show "P$n.answer" "P$n.Answer"; done
  show P8.lemma87 P8.Lemma87
  show P8.theorem81 P8.Theorem81
  show P11.concrete P11.Concrete
  for t in FreeFraction.free_fraction Homogeneous.homogeneous_gap \
           ElasticChecks.strict_void ElasticChecks.prescribed_pair ElasticChecks.penalty \
           SheetChecks.sheet_closure SheetChecks.single_sheet ElasticChecks.sheet_supremum; do thm "$t"; done
} > .lake/Statements.lean
lake env lean .lake/Statements.lean | tee .lake/statements.txt
total=$(grep -c "depends on axioms: " .lake/statements.txt || true)
clean=$(grep -c -F "depends on axioms: $AXIOMS" .lake/statements.txt || true)
if [ "$total" != 25 ] || [ "$clean" != 25 ]; then
  echo "expected 25 proofs resting on $AXIOMS, found $clean of $total" >&2; exit 1
fi

# 5. Kernel replay: every declaration the proofs use, Mathlib's included, is checked
#    again from scratch by Lean's kernel.
say "Kernel replay (leanchecker --fresh Milton): a few minutes, silent until it ends"
lake env leanchecker --fresh Milton

say "25 of 25 proofs compiled and replayed, each on $AXIOMS"
