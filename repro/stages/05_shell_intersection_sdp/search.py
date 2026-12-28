from model import *
import clarabel as cl,numpy as np,scipy.sparse as sp
def solve(m,mode):
 n=m.n; p=m.d//2; N=len(m.I) if mode=='R' else len(m.V)
 fac=sum(C(n,i)for i in range(p)); bound=2**n/fac
 sc=np.array([1]+[1/fac]*(len(m.I)-1)+[1/fac**2]*(N-len(m.I)))
 rows=m.base+([] if mode=='S' else m.rad)+([] if mode=='R' else m.lin)
 W=np.vstack((np.eye(N)[1:],np.array(rows,float)[:,:N]))*sc
 scale=1/np.max(abs(W),axis=1); W*=scale[:,None]
 cones=[cl.NonnegativeConeT(len(W))];arr=[W];diag={}
 if mode!='R':
  for key,(S,mat) in m.blocks.items():
   A=np.array(mat,float)*sc; u,v=np.tril_indices(len(S))
   q=1/np.sqrt(np.maximum(1e-30,abs(A[u==v]).max(axis=1)))
   A*= (q[u]*q[v]*np.where(u==v,1,2**.5))[:,None]
   diag[key]=q
   arr.append(A);cones.append(cl.PSDTriangleConeT(len(S)))
 W=np.vstack(arr);cfg=cl.DefaultSettings();cfg.presolve_enable=not (m.d==8 or (m.d==10 and n<=25));cfg.max_threads=1;cfg.verbose=False
 cfg.tol_gap_abs=cfg.tol_gap_rel=cfg.tol_feas=1e-10
 obj=np.array(m.obj[:N])*sc
 s=cl.DefaultSolver(sp.csc_matrix((N-1,N-1)),-obj[1:]/bound,sp.csc_matrix(-W[:,1:]),W[:,0],cones,cfg).solve()
 x=np.r_[1,s.x]*sc
 return np.array(m.obj[:N])@x,x,np.array(s.z)*bound,scale,diag,str(s.status)
if __name__=='__main__':
 for d in [6,8,10,12]:
  for n in range(12,29):
   m=Model(n,d)
   # The original second batch disabled presolve for d=8 and d=10 through n=25.
   a,b,h=[solve(m,t)for t in 'RSJ']
   print(n,d,*[round(z[0],7)for z in (a,b,h)],round(min(a[0],b[0])-h[0],7),*[z[-1]for z in (a,b,h)if z[-1] not in ('Solved','AlmostSolved')])
