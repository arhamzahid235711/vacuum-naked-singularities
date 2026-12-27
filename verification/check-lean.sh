#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail
cd "$(dirname "$0")/../formalization"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
case "${1:-}" in
  ""|--external) ;;
  *) echo 'usage: verification/check-lean.sh [--external]' >&2; exit 2 ;;
esac

out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
lean --version
lake --version
lake build
python3 ../verification/check-pins.py
lake env lean ../verification/Audit.lean | tee "$out/axioms"
python3 - "$out/axioms" <<'PY'
from pathlib import Path
import sys
files = [p for p in Path('.').rglob('*.lean') if '.lake' not in p.parts]
expected = {'.'.join(p.with_suffix('').parts) for p in files if p.name != 'Challenge.lean'}
actual = {line.split('\t')[1] for line in Path(sys.argv[1]).read_text().splitlines()
          if line.startswith('module\t')}
if expected != actual:
    raise SystemExit(f'Module mismatch. Missing {expected-actual}, unexpected {actual-expected}')
PY
python3 ../verification/correspondence.py --audit "$out/axioms"
targets=(Vacuum)
if [[ -f Solution.lean ]]; then targets+=(Solution); fi
lake env leanchecker -v "${targets[@]}"
[[ "${1:-}" == --external ]] || exit 0

# Export the proof closure of the named public declarations. This is separate
# from the local axiom check and the official Challenge/Solution comparison.
mapfile -t names < <(awk -F '\t' '$1=="theorem" || $1=="declaration" {print $2}' "$out/axioms")
(( ${#names[@]} > 0 ))
echo "Exporting ${#names[@]} named public declarations and their dependencies"
lake env leanexport "${targets[@]}" -- "${names[@]}" >"$out/project.ndjson"
lake env leanchecker --from-export "$out/project.ndjson"
lake env con-ron --verified --jobs=2 "$out/project.ndjson"
cat >"$out/nanoda.json" <<EOF
{
  "export_file_path": "$out/project.ndjson",
  "num_threads": 2,
  "permitted_axioms": ["Classical.choice", "Quot.sound", "propext"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_declars": [],
  "pp_to_stdout": true,
  "print_success_message": true
}
EOF
lake env nanoda_bin "$out/nanoda.json"
