import numpy as np, highspy, time, sys
import os
base=os.environ.get('R8_SCRATCH','/tmp/r8-scratch')+'/'
nv,nr=np.fromfile(base+'full_meta.bin',dtype=np.int32)
print('vars',nv,'rows',nr,flush=True)
starts=np.fromfile(base+'full_starts.bin',dtype=np.int32)
index=np.fromfile(base+'full_index.bin',dtype=np.int32)
value=np.fromfile(base+'full_value.bin',dtype=np.float64)
rhs=np.fromfile(base+'full_rhs.bin',dtype=np.float64)
# optional extra M rows file: triplets of var indices
import os
extra=[]
if os.path.exists(base+'m_cuts.npy'):
    extra=np.load(base+'m_cuts.npy')
    print('M cuts',len(extra),flush=True)
    nr2=nr+len(extra)
    starts2=np.empty(nr2+1,dtype=np.int32); starts2[:nr+1]=starts
    starts2[nr+1:]=starts[nr]+3*np.arange(1,len(extra)+1)
    index2=np.concatenate([index,extra.reshape(-1).astype(np.int32)])
    value2=np.concatenate([value,np.ones(3*len(extra))])
    rhs2=np.concatenate([rhs,np.full(len(extra),2.0)])
    starts,index,value,rhs,nr=starts2,index2,value2,rhs2,nr2
h=highspy.Highs(); h.silent()
solver=sys.argv[1] if len(sys.argv)>1 else 'pdlp'
h.setOptionValue('solver',solver); h.setOptionValue('threads',4)
h.setOptionValue('time_limit',600.0)
for opt,val in [('pdlp_optimality_tolerance',1e-10),('primal_feasibility_tolerance',1e-9),('dual_feasibility_tolerance',1e-9)]:
    try: print(opt,h.setOptionValue(opt,val))
    except Exception as e: print(opt,e)
lp=highspy.HighsLp(); lp.num_col_=int(nv); lp.num_row_=int(nr)
lp.col_cost_=-np.ones(nv); lp.col_lower_=np.zeros(nv); lp.col_upper_=np.ones(nv)
lp.row_lower_=np.full(nr,-highspy.kHighsInf); lp.row_upper_=rhs
lp.a_matrix_.format_=highspy.MatrixFormat.kRowwise
lp.a_matrix_.start_=starts; lp.a_matrix_.index_=index; lp.a_matrix_.value_=value
lp.sense_=highspy.ObjSense.kMinimize
t0=time.time(); print('passModel',h.passModel(lp),'t',time.time()-t0,flush=True)
t0=time.time(); h.run(); dt=time.time()-t0
info=h.getInfo()
print(solver,'obj',-info.objective_function_value,'t',dt,'status',h.getModelStatus(),
      'primal_infeas',info.max_primal_infeasibility,'dual_infeas',info.max_dual_infeasibility,flush=True)
sol=h.getSolution(); x=np.array(sol.col_value); rd=np.array(sol.row_dual)
print('x sum',x.sum(),'x nz',(x>1e-7).sum(),'x=1',(x>1-1e-7).sum(),'frac',((x>1e-7)&(x<1-1e-7)).sum())
print('rowdual nz',(abs(rd)>1e-9).sum(),'range',rd.min(),rd.max())
np.save(base+'full_x.npy',x); np.save(base+'full_rowdual.npy',rd)
