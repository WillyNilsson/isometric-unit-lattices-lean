#!/usr/bin/env bash
# Start in a fresh extraction. Use --cached only with matching package checkouts.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
lean --version
lake --version
python3 -B audit.py
mapfile -t libs < mathlib.list
if [[ "${1:-}" != "--cached" ]]; then lake exe cache get "${libs[@]}"; fi
lake build
f=$(mktemp)
trap 'rm -f -- "$f"' EXIT
(
  echo "import ExplicitTarget"
  echo "set_option pp.funBinderTypes true"
  echo "set_option pp.piBinderTypes true"
  echo "#check degree_twelve_counterexample"
  echo "#check degree_twelve_matrix_certificate"
  echo "#check degree_twelve_explicit_counterexample"
  while read -r theorem; do printf '#print axioms %s\n' "$theorem"; done < theorems.list
) | lake env lean --stdin | tee "$f"
python3 -B audit.py "$f"
lake env leanchecker --fresh -v ExplicitTarget
echo "Fresh kernel replay passed for the target with all its imports."
sha256sum -c Inputs.sha256
