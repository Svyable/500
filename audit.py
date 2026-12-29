"""Reject missing, duplicate, unexpected or nonstandard axiom reports."""
from pathlib import Path
import re
names = [
  "Fair.Derives.laws",
  "Fair.minimal_blocks",
  "Fair.injective_blocks",
  "Fair.sharpUpper",
  "Fair.lower",
  "Fair.scan",
  "Fair.ceiling",
  "Fair.witness",
  "Fair.regular_resolution_envelope"
]
s = Path("audit.log").read_text()
pairs = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", s)
if [n for n, _ in pairs] != names:
    raise ValueError(s)
for n, axioms in pairs:
    if set(filter(None, map(str.strip, axioms.split(',')))) - {"propext","Classical.choice","Quot.sound"}:
        raise ValueError((n, axioms))
print("All named axiom checks passed.")
