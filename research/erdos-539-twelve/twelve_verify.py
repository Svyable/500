"""Source-only exact-head build; each worker owns a disjoint proof shard."""
from pathlib import Path
import subprocess, sys, os, re
from concurrent.futures import ThreadPoolExecutor
ROOT=Path(__file__).resolve().parent
BASE=ROOT.parent/"erdos-539-small"
OUT=ROOT/"build";OUT.mkdir(exist_ok=True)
env=dict(os.environ);env["LEAN_PATH"]=str(OUT)+":"+env.get("LEAN_PATH","")
ALLOW={"propext","choice","Classical.choice","Quot.sound"}
def check(m):
    src=(ROOT/(m+".lean"))
    if not src.exists():src=BASE/(m+".lean")
    if not src.exists():raise FileNotFoundError(src)
    if re.search(r"\b(sorry|admit|native_decide|axiom)\b",src.read_text()):
        raise RuntimeError("Unexpected proof admission or native oracle: "+m)
    p=subprocess.run(["lean","-j","1","-DwarningAsError=true","-o",str(OUT/(m+".olean")),str(src)],cwd=src.parent,env=env,text=True,capture_output=True)
    print("BUILD",m,"EXIT",p.returncode,flush=True)
    if p.stdout: print(p.stdout,flush=True)
    if p.stderr: print(p.stderr,flush=True)
    p.check_returncode()
    for axioms in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",p.stdout):
        if not set(x.strip() for x in axioms.split(",")).issubset(ALLOW):
            raise RuntimeError((m,axioms))
def parallel(prefix,n,workers=3):
    with ThreadPoolExecutor(max_workers=workers) as ex:list(ex.map(check,(prefix+str(i) for i in range(n))))
def run(mods):
    for m in mods.split():check(m)
def replay(m):
    subprocess.run(["leanchecker",m],cwd=OUT,env=env,check=True)
mode=sys.argv[1]
if mode=="shard":
    i=int(sys.argv[2])
    run("TwelveKernel TwelveRData")
    for j in range(i,148,16):check("TwelveRNode"+str(j))
    check("TwelveRShard"+str(i))
    replay("TwelveRShard"+str(i))
elif mode=="core":
    run("Erdos539 EightSpine NineCatalog NineSearch NineActual NineCertBase NineFinish")
    parallel("NineCert",24)
    run("NineComplete TenExact DeletionResilience DefectResilience GapTableSpine StackedFibers ElevenSpine ElevenSearch ElevenActual ElevenCertBase ElevenFinish")
    parallel("ElevenCert",24)
    run("ElevenComplete TwelveKernel TwelveGap ProjectedCrossBudget TwelveCatalog TwelveSearch TwelveActual TwelveRestricted TwelvePartial TwelveFast TwelveCertBase TwelveBlocks TwelvePartialCheck TwelveFinish TwelveRestrictedCert")
    replay("TwelveRestrictedCert")
elif mode=="final":
    run("TwelveRKernelComplete TwelveRComplete")
    replay("TwelveRComplete")
    bad=OUT/"BadTwelve.lean"
    bad.write_text("""import TwelveRComplete
open Erdos539Small Erdos539Twelve
example : 11≤(cofactorSet ({2,4,6,9,12,18,27,36,54,81,162,243}:Finset ℕ)).card := by decide
""")
    reject=subprocess.run(["lean","-DwarningAsError=true",str(bad)],cwd=OUT,env=env,text=True,capture_output=True)
    if reject.returncode==0 or not re.search(r"(is false|decide.*failed|tactic.*decide|Tactic.*decide)",reject.stdout+reject.stderr):
        raise RuntimeError("Negative exact bound control not rejected for expected reason")
    print("False eleven-cofactor lower bound rejected by Lean.")
    for n in ["twelve_shadow_bound","twelve_exact_positive","twelve_exact"]:
        # Explicit audit of all three named endpoints is emitted by the source.
        require=(ROOT/"TwelveRComplete.lean").read_text().find("#print axioms "+n)
        if require<0:raise RuntimeError(n)
else:raise ValueError(mode)
