"""Reconstruct the 15,500 proof using wanli1145's pinned, prepared project."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LOCKS = {
    "sources.json": "b9deef13e57d648c871c02abba9efdbac4f3e8f2539a768d998aced1d429ed3a",
    "refs/check_scalar.py": "d01e58287500962778eb8eb2de58559e29b5621ca2866fa5db5200163ea20cf3",
    "bin/generate.py": "039253f58fd9287771d7e8a48c37e3f4ed8c5a1480e62b993b20d309eafee303",
    "bin/check_tables.py": "f33bcb51955df8c13aa042d9c6864000e7dcdf79c8f4936ed263d5ee88a4880b",
}
IMPORTS = """public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Contrapose
public import Mathlib.Tactic.Choose
"""


def require(ok, what):
    if not ok:
        raise ValueError(what)


def read(path, digest):
    b = path.read_bytes()
    require(sha256(b).hexdigest() == digest, f"SHA-256 mismatch for {path}")
    return b.decode()


def write(path, text):
    path.parent.mkdir(exist_ok=True, parents=True)
    path.write_bytes(text.encode())


def run(cwd, *args):
    subprocess.run([sys.executable, "-IBS", *args], cwd=cwd, check=True)


def adapt(name, text):
    if name in ("Cutoff298/Erdos617.lean", "Cutoff298/Residual.lean"):
        imports = IMPORTS
        if name.endswith("Residual.lean"):
            imports += "public import Cutoff298.Erdos617\n"
        imports += "public import Mathlib.Algebra.Order.BigOperators.Group.Finset\n"
        return text.replace("public import Mathlib.Tactic\n", imports)
    if name == "Cutoff298/Pivot.lean":
        return text.replace("public import Cutoff298.Erdos617",
                            "public import Mathlib.Algebra.BigOperators.Field\npublic import Cutoff298.Erdos617")
    if name in {"lakefile.toml", "lake-manifest.json", "Bound.lean",
                "Cutoff298/CaseAMass.lean", "New617/Config.lean", "New617/Frame.lean",
                "New617/Rank.lean", "New617/RankCredit.lean", "New617/RankRestart.lean"}:
        text = text.replace("17000", "15500").replace("17,000", "15,500")
    if name == "lakefile.toml":
        text = text.replace("Result", "Atlas617")
    if name == "Bound.lean":
        text = text.replace("New617.StrongPair", "New617.Fifth")
        text = text.replace("deficit_strong", "deficit_fifth")
    if name == "New617/RankCredit.lean":
        text = text.replace("(1620:ℝ)/10000", "(1:ℝ)/5").replace("0.838", "0.80")
    return text


def ranks(root):
    """A second check of the exact schedule, including the final rank jump."""
    lines = (root / "cases.txt").read_text().splitlines()[1:]
    require(len(lines) == 21, "rank count")
    b = Fraction(4, 5)
    for i, entry in enumerate(lines, 1):
        j, n, left, a, op = entry.split()
        require(int(j) == i and n == '17' and b == Fraction(left) > 0, entry)
        require(op == ("retry2" if i < 21 else "restart2"), entry)
        b = Fraction(4, 5) - (15 if i < 21 else 16) * Fraction(a)
    require(b == -Fraction(20117187, 625000000), b)


def build(src, out):
    pinned = {name: read(src/name, h) for name, h in LOCKS.items()}
    manifest = json.loads(pinned["sources.json"])
    lean = out/"lean"
    for name, h in manifest.items():
        if re.fullmatch(r"Result\.lean|New617/(Selector|Table\d+|Template|Obstruction|StrongPair)\.lean", name):
            continue
        write(lean/name, adapt(name, read(src/"lean"/name, h)))
    for name in ("cases.txt", "profiles.txt"):
        shutil.copyfile(HERE/name, out/name)
    ranks(out)
    shutil.copyfile(HERE/"Fifth.lean", lean/"New617/Fifth.lean")
    shutil.copyfile(HERE/"Atlas617.lean", lean/"Atlas617.lean")
    write(out/"refs/check_scalar.py", pinned["refs/check_scalar.py"])
    for name in ("bin/generate.py", "bin/check_tables.py"):
        text = pinned[name].replace("17000", "15500")
        text = text.replace("0.838", "0.80").replace("0.162", "0.20")
        # The old-reserve diagnostic now compares directly to the 17,000 proof.
        text = text.replace('old_initial=F("0.16")', 'old_initial=F("0.162")')
        write(out/name, text)
    run(HERE, "check_pair.py")
    run(lean, "../bin/generate.py")
    run(out, "refs/check_scalar.py", "lean/New617/Shrink.lean")
    run(out, "bin/check_tables.py", "15500")
    expected = {name: h for h, name in
                (line.split() for line in (HERE/"sources.sha256").read_text().splitlines())}
    files = {str(p.relative_to(lean)): p for p in lean.rglob("*") if p.is_file()}
    require(files.keys() == expected.keys(), files.keys() ^ expected.keys())
    for name, h in expected.items():
        read(files[name], h)
    print("Verified", len(files), "input files. Lean build is separate.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="prepared project/ directory from the pinned 17,000 repo")
    parser.add_argument("--out", type=Path, default=HERE/"build")
    args = parser.parse_args()
    dest = args.out.resolve()
    require(not dest.exists(), f"Choose a fresh output directory. Already exists: {dest}")
    dest.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as temp:
        out = Path(temp)/"project"
        out.mkdir()
        build(args.project.resolve(), out)
        out.rename(dest)
