import sys,ctypes,time,random,os
from pysat.solvers import Solver
from pysat.card import CardEnc
here=os.path.dirname(os.path.abspath(__file__)); L=ctypes.CDLL(here+'/orc.so')
m=int(sys.argv[1]);sym=int(sys.argv[2]);tl=float(sys.argv[3]);seed=int(sys.argv[4]); ntr=int(sys.argv[5]) if len(sys.argv)>5 else -1
random.seed(seed);t0=time.time(); y=m+1
n=0;V={}
perm=list(range(1,m+1))
def key(i,j):
    a,b=min(i,j),max(i,j)
    if sym:
        c,d=m+1-b,m+1-a
        if (c,d)<(a,b): a,b=c,d
    return a,b
ks=sorted({key(i,j) for i in range(0,m+2) for j in range(i+1,m+2)}-{(0,y)}); random.shuffle(ks)
for k in ks: n+=1;V[k]=n
v=lambda i,j:V[key(i,j)]
S=Solver(name='cadical153' if len(sys.argv)<7 else sys.argv[6]); 
def add(c): S.add_clause(sorted(set(c)))
R=range(1,m+1)
for i in R:
    add([v(i,j) for j in range(0,m+2) if j!=i])
    add([-v(0,i),-v(i,y)])
    for j in R:
        if i!=j: add([-v(0,i),-v(i,j)]); add([-v(i,y),-v(i,j)])
        for k in R:
            if j<k and i not in(j,k):
                add([-v(i,j),-v(i,k),v(j,k)])
                for l in R:
                    if l>k and l!=i: add([-v(i,j),-v(i,k),-v(i,l)])
D=int(os.environ.get('D','0')); NX=int(os.environ.get('NX','0'))
if D:
    c=(m+1)//2; add([v(c,c-D)]); add([v(c,c+D)])
    for i in R:
        if i in (c,c-D,c+D): continue
        for j in R:
            for k in R:
                if j<k and i not in (j,k): add([-v(i,j),-v(i,k)])
if NX:
    cc=CardEnc.equals(lits=[v(0,i) for i in R],bound=NX,top_id=n,encoding=1)
    for c_ in cc.clauses: add(c_)
buf=(ctypes.c_int*4000000)(); seen=set(); it=0
while time.time()-t0<tl:
    if not S.solve(): print('UNSAT D',D,'NX',NX,'m',m,'sym',sym,'iters',it,'clauses',len(seen),'t %.0f'%(time.time()-t0));sys.exit()
    M=set(x for x in S.get_model() if x>0); lab=[0]*(m+2); nl=2; done=set()
    for i in R:
        if i in done: continue
        if v(0,i) in M: lab[i]=0
        elif v(i,y) in M: lab[i]=1
        else:
            for j in R:
                if j==i or v(i,j) in M: lab[j]=nl;done.add(j)
            nl+=1
    arr=(ctypes.c_int*(m+2))(*lab); it+=1; new=0
    for mc in range(1,40):
        c=L.viol(m,arr,mc,3000,buf,4000000); p=0
        for _ in range(c):
            s=buf[p]; ch=[(buf[p+1+2*q],buf[p+2+2*q]) for q in range(s//2)]; p+=s+1
            for f in (0,1):
                cl=tuple(sorted({-(v(a,b) if not f else v(y-a,y-b)) for a,b in ch}))
                if cl not in seen: seen.add(cl);S.add_clause(list(cl));new+=1
        if c>0 : break
    if c==0: print('FOUND D',D,'NX',NX,m,sym,lab[1:m+1],'iters',it,'t %.0f'%(time.time()-t0)); sys.exit()
    if it%500==0: print(m,sym,it,len(seen),'mc',mc,'%.0f'%(time.time()-t0),flush=True)
print('TIMEOUT D',D,'NX',NX,'m',m,'sym',sym,'iters',it,len(seen),'last mc',mc)
