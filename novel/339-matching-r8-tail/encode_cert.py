"""Encode sparse integer dual weights (full_w_sparse_D2048.bin) as cert_full.bin.gz.
D and B below are the shipped certificate values; update if regenerating.
"""
import numpy as np, struct, gzip, os
import os
base=os.environ.get('R8_SCRATCH','/tmp/r8-scratch')+'/'
D=2048; B=1210903022
nv,nr=np.fromfile(base+'full_meta.bin',dtype=np.int32)
vars_=np.fromfile(base+'full_vars.bin',dtype=np.uint8).reshape(nv,8)
rowA=np.fromfile(base+'full_rowA.bin',dtype=np.int32); rowB=np.fromfile(base+'full_rowB.bin',dtype=np.int32)
kinds=np.fromfile(base+'full_kinds.bin',dtype=np.uint8)
w=np.fromfile(base+'full_w_sparse_D2048.bin',dtype=np.int64)
cuts=[]
for line in open(base+'cuts1.txt'):
    a,b,c,s=line.split(); cuts.append((int(a),int(b),int(c)))
NR=nr+len(cuts)
assert len(w)==NR
def beta(e):
    comp=[x for x in range(25) if x not in set(e.tolist())]
    return tuple(comp[2*i+1] for i in range(8))
out=bytearray()
rowsS=[];rowsP=[];rowsM=[]
for i in range(nr):
    if w[i]==0: continue
    if kinds[i]==0:
        lo,hi=int(rowA[i]),int(rowB[i])
        k=[j for j in range(8) if vars_[lo][j]!=vars_[hi][j]][0]
        rowsS.append((lo,k,int(w[i])))
    else:
        a,b=int(rowA[i]),int(rowB[i])
        if beta(vars_[a])==tuple(vars_[b].tolist()): c=a
        elif beta(vars_[b])==tuple(vars_[a].tolist()): c=b
        else: raise AssertionError((a,b))
        rowsP.append((c,int(w[i])))
for j,(a,b,c) in enumerate(cuts):
    wi=int(w[nr+j])
    if wi: rowsM.append((a,b,c,wi))
print('rows',len(rowsS),len(rowsP),len(rowsM))
rowsS.sort(); rowsP.sort(); rowsM.sort()
hdr=struct.pack('<8sqqqqq',b'M339R8C1',D,B,len(rowsS),len(rowsP),len(rowsM))
hdr=hdr+b'\0'*(64-len(hdr))
out+=hdr
for lo,k,wi in rowsS: out+=struct.pack('<IB3xq',lo,k,wi)
for c,wi in rowsP: out+=struct.pack('<IIq',c,0,wi)
for a,b,c,wi in rowsM: out+=struct.pack('<IIIiq',a,b,c,0,wi)
open(base+'cert_full.bin','wb').write(out)
with gzip.open(base+'cert_full.bin.gz','wb',compresslevel=9) as f: f.write(out)
print('bin',len(out),'gz',os.path.getsize(base+'cert_full.bin.gz'))
