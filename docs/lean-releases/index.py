"""Regenerate the tab-separated source list from pinned public releases (PyYAML)."""
import csv
import sys
from pathlib import Path
from urllib.request import urlopen

import yaml

OAI = "25d68c071b4859f800ddbe07a3d51f37830104d2"
ANT = "6bb031d7ecd6f25331359cd20e5d4333f389da9b"
root = f"https://github.com/openai/math/blob/{OAI}/lean/"
url = f"https://raw.githubusercontent.com/openai/math/{OAI}/lean/formalization.yaml"
data = Path(sys.argv[1]).read_bytes() if len(sys.argv) > 1 else urlopen(url, timeout=60).read()
catalog = yaml.safe_load(data)
results = catalog["status"]["main_results"]
assert len(catalog["sources"]) == 203
assert len(results) == 299 and len({x["comparator_config"] for x in results}) == 236
out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
out.writerow(["scope", "name", "source", "configuration_or_pin"])
for row in results:
    out.writerow(["declaration", row["declaration"], root + row["file"],
                  root + row["comparator_config"]])
for project in ["zeta23", "3sum-apsp", "eth", "vp-vnp", "lattices", "isp-hilbert-spaces"]:
    out.writerow(["project", project, f"https://github.com/anthropics/formal-math/tree/{ANT}/{project}",
                  f"https://github.com/anthropics/formal-math/blob/{ANT}/{project}/lean-toolchain"])
