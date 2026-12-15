"""Run inside the reconstructed Lean project with lake env after building Atlas617."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ENDPOINTS = {
    "CaseA.Model.deficit_fifth", "CaseA.seed_exists", "Balanced15500.missing",
    "Balanced15500.colors", "Balanced15500.cutoff", "Balanced15500.erdos_617_ge_15500",
}


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def replay(module):
    # Separate processes keep the cost of simultaneously loading Mathlib bounded.
    run = subprocess.run(["leanchecker", "-v", module], text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         env=dict(os.environ, LEAN_NUM_THREADS="1"))
    require(run.returncode == 0 and f"replaying {module}" in run.stdout.splitlines(),
            (module, run.returncode, run.stdout))
    return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    version = subprocess.check_output(["lean", "--version"], text=True)
    require("version 4.36.0," in version, version)
    modules = []
    for row in (HERE/"sources.sha256").read_text().splitlines():
        digest, name = row.split()
        src = Path(name).read_bytes()
        require(sha256(src).hexdigest() == digest, name)
        if name.endswith(".lean"):
            require(not re.search(rb"\b(sorry|admit|native_decide|sorryAx|axiom)\b", src), name)
            modules.append(name[:-5].replace("/", "."))
    require(len(modules) == len(set(modules)) == 90, "expected 90 Lean modules")
    result = subprocess.check_output(["lean", "-s65536", "-DwarningAsError=true",
                                      "Atlas617.lean"], text=True)
    print(result, flush=True)
    audit = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", result)
    require({name for name, _ in audit} == ENDPOINTS, result)
    for name, axioms in audit:
        require(set(axioms.split(", ")) == {"propext", "Classical.choice", "Quot.sound"}, name)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for module in pool.map(replay, modules):
            print("PASS", module, flush=True)
    print("PASS all 90 modules and six endpoint audits")


if __name__ == "__main__":
    main()
