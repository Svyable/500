"""Run selected local Palomar checks with PalomarSubmission on PYTHONPATH."""
from pathlib import Path
import json
import sys
from scripts import submission_contract as metadata
from scripts import source_requirements as sources
from scripts import verify_submission as verification

root = Path(sys.argv[1]).resolve()
print("Lean", verification.supported_toolchain((root / "lean-toolchain").read_text().strip()))
print("Targets", verification.load_comparator_config(root / "comparator.json")["theorem_names"])
result, issues = sources.inspect_lean_sources(root)
print("Lean files", result["files_checked"])
if issues:
    raise SystemExit([str(issue) for issue in issues])
record = metadata.load_formalization_metadata(root / "formalization.yaml")
print("Metadata", record["project"]["name"])
claims = json.loads((root / "comparator.json").read_text())["theorem_names"]
if set(claims) != {entry["lean"] for entry in record["alignment"]["statements"]}:
    raise SystemExit("Alignment differs from the Comparator targets")
try:
    license_file = verification.repository_license_file(root)
except verification.LicenseValidationError as exc:
    raise SystemExit(str(exc))
print("Root licence file", license_file.name)
print("The registry still needs to detect the licence, run its verification and review the record.")
