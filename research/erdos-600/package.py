"""Boundary controls and deterministic source archive for the even-offset theorem."""
from hashlib import sha256
from math import gcd
from pathlib import Path
from zipfile import ZipFile, ZipInfo

root = Path(__file__).resolve().parent
trials = ties = 0
for q in range(4, 81):
    for p in range(1, q//4 + 1):
        if gcd(p, q) != 1:
            continue
        for n in range(1, 201):
            a = (p*n*n + q-1)//q
            d = (2*a + n-1)//n
            b = a+d
            e = (2*b+n)//(n+1)
            if q*(b+e) < p*(n+2)**2:
                raise ValueError((p,q,n))
            trials += 1
            ties += q*(b+e) == p*(n+2)**2
if (trials,ties) != (98200,100):
    raise ValueError((trials,ties))
print(trials, "rounding controls,", ties, "equalities")

names = "Packing Clone Count Tensor Gap Ladder Grid Above ResidueFour OddPage Seventeen Replay".split()
files = [n+".lean" for n in names] + [
    "lean-toolchain", "check.sh", "controls.py", "LADDER.md", "package.py", "README.md", "PALOMAR.md", "RESIDUE-FOUR.md", "ODD-PAGE.md", "SEVENTEEN.md"]
data = {name: (root/name).read_bytes() for name in files}
license_path = root/"LICENSE"
if not license_path.is_file():
    license_path = root.parents[1]/"LICENSE"
data["LICENSE"] = license_path.read_bytes()
data["SHA256SUMS"] = "".join(
    f"{sha256(payload).hexdigest()}  {name}\n"
    for name,payload in sorted(data.items())).encode()
out = root/"EvenDensity.zip"
with ZipFile(out,"w") as z:
    for name,payload in sorted(data.items()):
        z.writestr(ZipInfo(name),payload)
print(sha256(out.read_bytes()).hexdigest(),out.name)
