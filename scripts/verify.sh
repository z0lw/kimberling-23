#!/usr/bin/env bash
# Run from any directory, with Lean/Lake from the pinned toolchain in PATH.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
export MATHLIB_NO_CACHE_ON_UPDATE=1
unset LEAN_PATH
main_only=0
for arg in "$@"; do
  case "$arg" in
    --main) main_only=1 ;;
    --all) ;;
    --help|-h) python3 scripts/check_export.py --help; exit 0 ;;
    *) printf 'Usage: bash scripts/verify.sh [--main] [--all]\n' >&2; exit 2 ;;
  esac
done
if [[ "${SKIP_MATHLIB_CACHE:-0}" != 1 ]]; then
  mapfile -t imports < <(sed -n 's/^public import \(Mathlib\.[A-Za-z0-9_.]*\)$/\1/p' SpecialNumbers/*.lean | LC_ALL=C sort -u)
  lake exe cache get "${imports[@]}"
fi
if [[ "$main_only" == 1 ]]; then
  lake build SpecialNumbers.Answer
  lake env lean scripts/Review.lean
  python3 scripts/check_export.py "$@"
  exit 0
fi
lake build SpecialNumbers
lake env lean SpecialNumbers.lean
python3 scripts/check_export.py "$@"
python3 -m scripts.crosscheck
python3 -m unittest discover -s tests -v
