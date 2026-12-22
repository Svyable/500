"""Rebuild the cut-twin submission candidate and export a source-only zip."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import tempfile
import zipfile

root = Path(__file__).resolve().parent
os.chdir(root)
modules = "Twins Sharp Control GraphCuts WeightedCuts RootedGraph PartitionSupport PartitionMultiplicity Release".split()
sources = [name + ".lean" for name in modules]
files = sources + ["audit.py", "lean-toolchain", "README.md", "ORDINARY.md",
                   "PALOMAR.md", "release.py"]
license_path = root / "LICENSE"
if not license_path.is_file():
    license_path = root.parents[1] / "LICENSE"
payload = {name: Path(name).read_bytes() for name in files}
payload["LICENSE"] = license_path.read_bytes()
manifest = "".join(hashlib.sha256(data).hexdigest() + "  " + name + "\n"
                   for name, data in sorted(payload.items())).encode()
if Path("SHA256SUMS").exists() and Path("SHA256SUMS").read_bytes() != manifest:
    raise SystemExit("source checksum mismatch")
payload["SHA256SUMS"] = manifest
version = subprocess.check_output(["lean", "--version"], text=True)
if "version 4.19.0," not in version:
    raise SystemExit(version)
print(version, flush=True)
if not __debug__:
    raise SystemExit("enable Python assertions")
with tempfile.TemporaryDirectory() as tmp:
    env = dict(os.environ, LEAN_PATH=tmp)
    for mod in modules:
        src = Path(mod + ".lean")
        if re.search(r"^\s*(?:axiom|constant|opaque|unsafe)\b|\b(?:sorry|sorryAx|native_decide)\b|^\s*admit\b",
                     src.read_text(), re.M):
            raise SystemExit("unexpected declaration or tactic in " + mod)
        result = subprocess.run(["lean", "-DwarningAsError=true", "-o",
                                 str(Path(tmp) / (mod + ".olean")), str(src)],
                                env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        if mod == "Release":
            rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout)
            names = {"CutTwins.Release.fourteen", "CutTwins.Release.thirty",
                     "CutTwins.Release.thirteen", "CutTwins.Release.seventeen",
                     "CutTwins.Release.quadratic", "CutTwins.Release.eventual",
                     "CutTwins.Release.thirty_small", "CutTwins.Release.sixtyTwo",
                     "CutTwins.Release.factor_gap", "CutTwins.Release.factor_gap_three",
                     "CutTwins.Release.fifteen",
                     "CutTwins.Release.sixteen",
                     "CutTwins.Release.eighteen",
                     "CutTwins.Release.interpolated",
                     "CutTwins.Release.all_ge_thirteen",
                     "CutTwins.Graph.Painted.book_tower"}
            if len(rows) != len(names) or {n for n,_ in rows} != names:
                raise SystemExit("missing target audit")
            for name, ax in rows:
                if not set(ax.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
                    raise SystemExit("unexpected axiom for " + name)
subprocess.run(["python3", "audit.py"], check=True)
out = Path("Stanley511.zip")
with zipfile.ZipFile(out, "w") as z:
    for name, data in sorted(payload.items()):
        item = zipfile.ZipInfo(name, (2026, 12, 21, 0, 0, 0))
        item.external_attr = 0o100644 << 16
        z.writestr(item, data)
print(hashlib.sha256(out.read_bytes()).hexdigest(), out)
