"""Export a standalone Palomar directory from a verified source checkout."""
import argparse
import hashlib
from pathlib import Path
import shutil

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--license-file", required=True, type=Path)
    parser.add_argument("--spdx", required=True)
    args = parser.parse_args()
    src = Path(__file__).resolve().parent
    dst = args.output
    if not args.license_file.is_file() or not args.license_file.stat().st_size:
        parser.error("Supply the approved licence for the standalone snapshot.")
    if not all(c.isalnum() or c in ".-" for c in args.spdx) or not args.spdx:
        parser.error("Supply a single SPDX identifier.")
    dst.mkdir(parents=True, exist_ok=False)
    for name in ("Solution.lean", "lean-toolchain", "comparator.json", "lakefile.toml", "README.md"):
        shutil.copyfile(src / name, dst / name)
    shutil.copyfile(args.license_file, dst / "LICENSE")
    for name, marker, value in (("Challenge.lean", "@PROOF@", "sorry"),
                                ("formalization.yaml", "@LICENSE@", args.spdx)):
        template = (src / (name + ".in")).read_text(encoding="utf-8")
        if template.count(marker) != 1:
            raise ValueError(name)
        (dst / name).write_text(template.replace(marker, value), encoding="utf-8")
    checksums = [hashlib.sha256(p.read_bytes()).hexdigest() + "  " + p.name
                 for p in sorted(dst.iterdir())]
    (dst / "SHA256SUMS").write_text("\n".join(checksums) + "\n", encoding="utf-8")

if __name__ == "__main__":
    main()
