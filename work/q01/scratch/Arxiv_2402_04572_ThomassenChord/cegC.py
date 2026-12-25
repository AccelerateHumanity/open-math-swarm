# search: cycle C_n + independent outside vertices, each cycle vertex has exactly 1 outside nbr, each outside vertex >=3 nbrs, no longer cycle
import sys,ctypes,time,os
from pysat.solvers import Solver
here=os.path.dirname(os.path.abspath(__file__));L=ctypes.CDLL(here+'/orcC.so')
n=int(sys.argv[1]);s=int(sys.argv[2]);tl=float(sys.argv[3]);t0=time.time()
R=range(n);V={};cnt=0
def key(i,j): return min((min((i+q)%n,(j+q)%n),max((i+q)%n,(j+q)%n)) for q in range(0,n,s))
for i in R:
    for j in range(i+1,n):
        k=key(i,j)
        if k not in V: cnt+=1;V[k]=cnt
K=[[0 if i==j else V[key(i,j)] for j in R] for i in R]
S=Solver(name='cadical153')
for i in R:
    S.add_clause([-K[i][(i+1)%n]])
    O=[j for j in R if j!=i]
    S.add_clause(sorted({K[i][j] for j in O}))
    for j in O: # at least two partners
        S.add_clause([-K[i][j]]+[K[i][k] for k in O if k!=j])
        for k in O:
            if j<k:S.add_clause([-K[i][j],-K[i][k],K[j][k]])
buf=(ctypes.c_int*4000000)();seen=set();it=0
while time.time()-t0<tl:
    if not S.solve(): print('UNSAT n',n,'shift',s,'it',it,'cl',len(seen),'t %.0f'%(time.time()-t0),flush=True);sys.exit()
    M=set(x for x in S.get_model() if x>0);lab=[-1]*n;c=0
    for i in R:
        if lab[i]<0:
            lab[i]=c
            for j in R:
                if j!=i and K[i][j] in M: lab[j]=c
            c+=1
    it+=1
    for mc in range(1,40):
        k=L.violC(n,(ctypes.c_int*n)(*lab),mc,2000,buf,4000000);p=0
        for _ in range(k):
            z=buf[p];ch=[(buf[p+1+2*q],buf[p+2+2*q]) for q in range(z//2)];p+=z+1
            cl={-K[a][b] for a,b in ch}|{K[ch[a][0]][ch[b][0]] for a in range(len(ch)) for b in range(a)}
            cl=tuple(sorted(cl))
            if cl not in seen: seen.add(cl);S.add_clause(list(cl))
        if k: break
    if not k: print('FOUND n',n,'shift',s,lab,flush=True);sys.exit()
print('TIMEOUT n',n,'shift',s,'it',it,'mc',mc,flush=True)
