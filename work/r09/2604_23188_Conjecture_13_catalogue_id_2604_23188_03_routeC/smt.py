import sys,time,itertools
from multiprocessing import Pool
from z3 import *
import lb
class ZOps:
    @staticmethod
    def ite(c,a,b):
        if isinstance(c,bool): return a if c else b
        return If(c,a,b)
    @staticmethod
    def And(*c): return And(*c)
    @staticmethod
    def Or(*c): return Or(*c)
    @staticmethod
    def half(x): return x/2
def job(a):
    r,slack,par,big=a
    # split: parity vector, index of longest a-run and longest b-run
    k=Ints(' '.join('k%d'%i for i in range(r))); L=[2*k[i]+par[i] for i in range(r)]
    s=SolverFor('QF_LIA')
    s.set('timeout',600000)
    for i in range(r): s.add(k[i]>=(0 if par[i] else 1)); s.add(L[i]<=L[big[i%2]])
    s.add(sum(L[0::2])>=4,sum(L[1::2])>=4)
    s.add(lb.LB(L,ZOps)<lb.F(L,ZOps)+slack)
    t=time.time(); res=s.check()
    m=[s.model().eval(x).as_long() for x in L] if res==sat else None
    return str(res),time.time()-t,par,big,m
if __name__=='__main__':
    r=int(sys.argv[1]);slack=int(sys.argv[2]);P=int(sys.argv[3])
    jobs=[(r,slack,p,(i,j)) for p in itertools.product((0,1),repeat=r) for i in range(0,r,2) for j in range(1,r,2)]
    # reversal symmetry (for even r reversal also exchanges the letters a and b)
    rev=lambda j:(j[2][::-1],(r-1-j[3][0],r-1-j[3][1]) if r%2 else (r-1-j[3][1],r-1-j[3][0]))
    jobs=[j for j in jobs if (j[2],j[3])<=rev(j)]
    cnt={};mt=0;t0=time.time()
    with Pool(P) as pool:
        for q in pool.imap_unordered(job,jobs):
            cnt[q[0]]=cnt.get(q[0],0)+1;mt=max(mt,q[1])
            if sum(cnt.values())%100==0: print(sum(cnt.values()),len(jobs),round(time.time()-t0),flush=True)
            if q[0]!='unsat' and cnt[q[0]]<=4: print(q,flush=True)
    print('runs',r,'claim LB>=F+',slack,'cases',len(jobs),cnt,'max time %.1f total %.1f'%(mt,time.time()-t0))
