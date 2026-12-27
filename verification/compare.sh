#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Run the shipped Linux comparator on a fresh copy of the local source.
set -euo pipefail
cd "$(dirname "$0")/../formalization"
[[ "$(id -u)" != 0 ]] || { echo "Comparator requires a non-root account" >&2; exit 1; }
for binary in lake bwrap leanexport lean python3 con-ron nanoda_bin; do
  command -v "$binary" >/dev/null
done
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
prefix="$(lean --print-prefix)"
out="$(realpath -m "${1:-../build/comparison}")"
mkdir -p "$out"
run="$(mktemp -d "$out/run-XXXXXXXX")"
echo "Temporary project $run"
trap 'rm -rf "$run"' EXIT
cp -R Vacuum Vacuum.lean Challenge.lean Solution.lean lean-toolchain lakefile.toml \
    lake-manifest.json comparator.json "$run"/
cd "$run"
unset LEAN_PATH LEAN_SRC_PATH TMPDIR
lean --version
lake --version
sha256sum Challenge.lean Solution.lean comparator.json lake-manifest.json lean-toolchain
python3 - "$prefix" <<'PY'
import json
from pathlib import Path
import sys
cfg = json.loads(Path("comparator.json").read_text())
tools = Path(sys.argv[1]) / "bin"
cfg["external_kernels"] = {"con-ron": [str(tools / "con-ron")], "nanoda": [str(tools / "nanoda_bin")]}
Path("local-check.json").write_text(json.dumps(cfg, indent=2) + "\n")
PY
# Cache only trusted external dependencies before entering the comparison.
# No project-level build products are copied into this temporary tree.
lake exe cache get >"$out/dependencies.log" 2>&1 || {
  tail -c 2000 "$out/dependencies.log" >&2
  exit 1
}
test ! -e .lake/build/lib/lean/Vacuum.olean
test ! -e .lake/build/lib/lean/Challenge.olean
test ! -e .lake/build/lib/lean/Solution.olean

cmd=(lake comparator --config local-check.json --json)
if [[ ! -d /run/user ]]; then
  # A private /run/user satisfies bubblewrap on stripped-down compute images.
  # Comparator's own inner sandbox stays enabled.
  cmd=(bwrap --ro-bind / / --bind "$PWD" "$PWD" --tmpfs /run --dir /run/user
       --tmpfs /tmp --dev /dev --proc /proc --chdir "$PWD" -- "${cmd[@]}")
fi
code=0
"${cmd[@]}" >"$out/comparator.json" 2>"$out/comparator.stderr" || code=$?
python3 - "$out/comparator.json" "$code" <<'PY'
import json, sys
from pathlib import Path
data = json.loads(Path(sys.argv[1]).read_text())
if sys.argv[2] != "0" or data.get("judgement") != "accepted" or not data.get("sandboxed"):
    print("Comparator exit code", code, "and judgement", data.get("judgement"), file=sys.stderr)
    for key, stage in data.get("report", {}).items():
        if stage.get("judgement") == "failure":
            print(key, json.dumps(stage.get("output"))[-1800:], file=sys.stderr)
    raise SystemExit("Comparator did not accept in sandbox. Inspect " + sys.argv[1])
report = data["report"]
for stage in ["resolve_dependencies", "build_challenge", "build_solution",
              "export_challenge", "export_solution", "compare_statements", "check_axioms"]:
    if report[stage]["judgement"] != "success":
        raise SystemExit("Failed at " + stage)
for kernel in ["Lean default", "con-ron", "nanoda"]:
    if report["kernel_reports"][kernel]["judgement"] != "success":
        raise SystemExit("Failed kernel " + kernel)
    print(kernel, "accepted")
print("Sandboxed statement comparison and axiom check passed")
PY
