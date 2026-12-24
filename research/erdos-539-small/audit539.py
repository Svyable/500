"""Independent strict RUP validation, exact CNF/LRAT source and bounded witnesses.
No Python assert statements: -O keeps all checks."""
from pathlib import Path
from hashlib import sha256
from math import gcd
import base64,gzip
ROOT=Path(__file__).resolve().parent

PROOF_SHA='1b696be3775d6582b7a776c2507b2cc12f694d0d772f8595e56d7d5c66242a98'
CNF_SHA='bc46f2c697807c13075294fe97ae3e292a0f3736d1f7162b7fbb2fbd7b57eb79'

def require(condition,message):
    if not condition: raise ValueError(message)

def unpack():
    folder=ROOT/'e539cert'
    proof=gzip.decompress(base64.b64decode(''.join(p.read_text() for p in sorted(folder.glob('proof.lrat.gz.b64.part*')))))
    require(sha256(proof).hexdigest()==PROOF_SHA,'proof SHA mismatch')
    (folder/'proof.lrat').write_bytes(proof)
    require(sha256((folder/'input.cnf').read_bytes()).hexdigest()==CNF_SHA,'CNF SHA mismatch')
    return folder

def check(cnf,proof):
    rows=cnf.splitlines(); _,_,nv,nc=rows[0].split(); nv,nc=int(nv),int(nc)
    clauses={}
    for i,row in enumerate(rows[1:],1):
        nums=list(map(int,row.split())); require(nums[-1]==0,'CNF termination')
        require(all(0<abs(v)<=nv for v in nums[:-1]),'invalid variable')
        clauses[i]=nums[:-1]
    require(len(clauses)==nc,'clause count')
    last=nc; empty=False; count=0
    for line in proof.splitlines():
        nums=list(map(int,line.split())); idx=nums[0]; sep=nums.index(0,1)
        require(idx>last and nums[-1]==0,'LRAT order/termination')
        clause,hints=nums[1:sep],nums[sep+1:-1]
        require(all(0<abs(v)<=nv for v in clause),'LRAT literal range')
        signs=set(-v for v in clause)
        require(not any(-v in signs for v in signs),'unexpected tautology')
        conflict=False
        for h in hints:
            require(not conflict and h in clauses and h<idx,'LRAT hint order')
            c=clauses[h]
            require(not any(v in signs for v in c),'satisfied hint')
            rem=set(v for v in c if -v not in signs)
            if not rem: conflict=True
            else:
                require(len(rem)==1,'non-unit hint')
                signs.add(next(iter(rem)))
        require(conflict,'no contradiction')
        clauses[idx]=clause; last=idx; count+=1
        if not clause: empty=True
    require(empty and clauses[last]==[],'no final empty clause')
    return nv,nc,count

def cof(A):
    return {a//gcd(a,b) for a in A for b in A}

def main():
    folder=unpack()
    cnf=(folder/'input.cnf').read_text();proof=(folder/'proof.lrat').read_text()
    print('Independent RUP proof:',check(cnf,proof))
    lines=proof.splitlines()
    # Remove the final contradictory unit propagation list.
    idx=lines[-1].split()[0]
    bad='\n'.join(lines[:-1]+[idx+' 0 0'])
    try: check(cnf,bad)
    except ValueError: print('Missing-final-hint negative control rejected')
    else: raise ValueError('corrupt proof unexpectedly accepted')
    for n in range(1,7):
        require(len(cof([2**i for i in range(n)]))==n,'power-chain witness')
    require(cof([2,3,4,6,9,12,18])=={1,2,3,4,6,9},'seven-element witness')
    print('All attaining witnesses matched')

if __name__=='__main__': main()
