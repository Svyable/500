#!/usr/bin/env python3
"""Prepare exact Svyable verifier interface and regenerate deterministic shards."""
import hashlib, shutil, sys
from pathlib import Path

repo, out = map(lambda x: Path(x).resolve(), sys.argv[1:])
src = repo / "novel/339-matching-r8-tail"
out.mkdir(parents=True, exist_ok=True)
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
pins = {
    "Verifier.lean": "778424cfa69142da61f3c6640aff65fa20aee515dc36faf125772926411bd8e0",
    "cert_full.bin.gz": "3b16c32d4a8eb8baa834fd7c9762cf8698df5d54d60d292e4aa3361dd285baa8",
    "pack_storedok_probe.py": "94497bd12cc0ef0457f41bffbc28535f8fbef6a99955ddaf1b29d8a3a4d7dc58"
}
for name, expected in pins.items():
    if digest(src / name) != expected:
        raise SystemExit(f"source revision mismatch: {name}")
    if name != "Verifier.lean":
        shutil.copyfile(src / name, out / name)
text = (src / "Verifier.lean").read_text()
marker = "/-! ### Stratified chunk probe:"
if text.count(marker) != 1:
    raise SystemExit("bad source boundary")
prefix = text.split(marker)[0]
# Only packaging directives and the closing namespace are added to the exact
# source prefix. The already merged proof declarations are not rewritten.
(out / "Verifier.lean").write_text("module\n@[expose] public section\n" + prefix +
                                 "\nend ProofAtlas500.MatchingR8Verifier\n")
for name in ("ShardComposition.lean", "generate_shards.py"):
    shutil.copyfile(Path(__file__).resolve().parent / name, out / name)
