# the same queries decided by a second solver, cvc5 (through SMT-LIB2 text): cv.py r slack procs
import sys,itertools,time
from multiprocessing import Pool
import cvc5
from z3 import *
import lb,smt
def job(a):
    r,slack,par,big=a
    k=Ints(' '.join('k%d'%i for i in range(r))); L=[2*k[i]+par[i] for i in range(r)]
    s=Solver()
    for i in range(r): s.add(k[i]>=(0 if par[i] else 1)); s.add(L[i]<=L[big[i%2]])
    s.add(sum(L[0::2])>=4,sum(L[1::2])>=4); s.add(lb.LB(L,smt.ZOps)<lb.F(L,smt.ZOps)+slack)
    tm=cvc5.TermManager(); c=cvc5.Solver(tm); c.setOption('tlimit-per','300000')
    p=cvc5.InputParser(c); p.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6,'(set-logic QF_LIA)\n'+s.to_smt2(),'q'); sm=p.getSymbolManager(); out=''
    while True:
        cmd=p.nextCommand()
        if cmd.isNull(): break
        out+=cmd.invoke(c,sm)
    return out.strip()
if __name__=='__main__':
    r,slack,P=map(int,sys.argv[1:]); t=time.time(); cnt={}
    jobs=[(r,slack,p,(i,j)) for p in itertools.product((0,1),repeat=r) for i in range(0,r,2) for j in range(1,r,2)]
    with Pool(P) as pool:
        for q in pool.imap_unordered(job,jobs): cnt[q]=cnt.get(q,0)+1
    print('cvc5 runs',r,'slack',slack,'cases',len(jobs),cnt,'%.0fs'%(time.time()-t))
