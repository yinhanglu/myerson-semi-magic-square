#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "$0")/.."
external=false
if [[ "${1-}" == "--external" && $# -eq 1 ]]; then
  external=true
elif [[ $# -ne 0 ]]; then
  printf 'Usage: bash scripts/verify.sh [--external]\n' >&2
  exit 2
fi
export LC_ALL=C
logs=verification-local
mkdir -p "$logs"

python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
expected = "b65d4a7da266b9ca10ae555b3aceea72ab37eaffcf4b9b4ec5d3f42182ec5faf"
actual = sha256(Path("MyersonSemiMagicModThree.lean").read_bytes()).hexdigest()
if actual != expected:
    raise SystemExit("Original Lean source hash does not match")
print(f"Original Lean SHA-256: {actual}")
PY

lake env lean --version
lake build | tee "$logs/build.txt"
lake env lean scripts/Audit.lean | tee "$logs/axioms.txt"
lake env leanchecker -v MyersonSemiMagicModThree MyersonSharpBounds | tee "$logs/module-replay.txt"

export_file="$logs/theorems.ndjson"
lake env leanexport MyersonSharpBounds -- \
  Myerson.semi_magic_mod_three \
  Myerson.SharpBounds.zero_line_sum_upper \
  Myerson.SharpBounds.nonzero_line_sum_upper \
  Myerson.SharpBounds.opposite_rows_lower \
  Myerson.SharpBounds.lowerExample_line_sum \
  Myerson.SharpBounds.lowerExample_card \
  Myerson.SharpBounds.worstCase_bounds \
  Myerson.SharpBounds.zero_line_sum_exact_multiple > "$export_file"

python3 - "$export_file" "$logs/nanoda.json" <<'PY'
import json
import sys
from pathlib import Path

export_path, config_path = map(Path, sys.argv[1:])
allowed = {"Classical.choice", "Quot.sound", "propext"}
names = {0: ""}
axioms = set()
with export_path.open() as stream:
    for line in stream:
        record = json.loads(line)
        if "in" in record:
            component = record.get("str") or record["num"]
            parent = names[component["pre"]]
            tail = str(component.get("str", component.get("num")))
            names[record["in"]] = f"{parent}.{tail}" if parent else tail
        if "axiom" in record:
            axioms.add(names[record["axiom"]["name"]])
if axioms != allowed:
    raise SystemExit(f"Unexpected export axioms: {sorted(axioms)}")
print(f"Export axioms: {', '.join(sorted(axioms))}")
config_path.write_text(json.dumps({
    "use_stdin": False,
    "export_file_path": str(export_path),
    "permitted_axioms": sorted(allowed),
    "unpermitted_axiom_hard_error": True,
    "num_threads": 4,
    "nat_extension": True,
    "string_extension": True,
    "print_success_message": True,
}, indent=2) + "\n")
PY

lake env leanchecker --from-export "$export_file" | tee "$logs/export-replay.txt"
if $external; then
  lake env nanoda_bin "$logs/nanoda.json" | tee "$logs/nanoda.txt"
  lake env con-ron --verified --jobs=4 "$export_file" 2>&1 | tee "$logs/con-ron.txt"
fi

python3 scripts/order_four.py > "$logs/order-four.json"
cmp verification/order-four.json "$logs/order-four.json"
python3 scripts/order_four_crosscheck.py | tee "$logs/order-four-crosscheck.txt"
printf 'Verification completed successfully.\n'
