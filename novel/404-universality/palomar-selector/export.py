"""Run with one fresh output directory as argument."""
from pathlib import Path
import shutil
import sys

here = Path(__file__).resolve().parent
src = here.parent
dst = Path(sys.argv[1])
dst.mkdir()
for name in ("comparator.json", "lakefile.toml", "lake-manifest.json", "formalization.yaml", "verify.sh"):
    shutil.copyfile(here / name, dst / name)
shutil.copyfile(src / "lean-toolchain", dst / "lean-toolchain")
shutil.copyfile(src.parents[1] / "LICENSE", dst / "LICENSE")
challenge = (here / "Challenge.lean.in").read_text()
assert challenge.count("@PROOF@") == 2
(dst / "Challenge.lean").write_text(challenge.replace("@PROOF@", "sorry"))
base = (src / "Solution.lean").read_text()
assert base.startswith("import Init\n")
base = "module\n\npublic import Init\n\npublic section\n" + base.removeprefix("import Init\n")
proof = (src / "Selector.lean").read_text()
assert proof.startswith("import Solution\n")
(dst / "Solution.lean").write_text(base + "\n" + proof.removeprefix("import Solution\n"))
note = (src / "SELECTOR.md").read_text().split("Run `bash selector.sh`")[0]
note = note.replace("[Selector.lean](Selector.lean)", "[Solution.lean](Solution.lean)").replace(
    "[earlier theorem](README.md)", "earlier theorem Fixed.universality")
(dst / "README.md").write_text(note + (here / "AUDIT.md").read_text())
