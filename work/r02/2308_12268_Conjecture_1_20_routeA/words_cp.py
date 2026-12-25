# Generalisation test: word c over {1..r}; edges = increasing position tuples with colours 1,..,r.
# min hitting set of coloured P^(m) copies vs T(c)= #edges whose k=m-1 step alternating shift is valid.
import random,sys,time
from itertools import combinations,product
from ortools.sat.python import cp_model
def analyse(c,r,m,w,better=True):
    pos=[[p for p,x in enumerate(c) if x==i] for i in range(r)]
    k=m-1
    E=[e for e in product(*pos) if all(e[i]<e[i+1] for i in range(r-1))]
    T=0
    for e in E:
        f=[]
        for i in range(r):
            j=pos[i].index(e[i])+(k if i%2==0 else -k)
            if not 0<=j<len(pos[i]): break
            f.append(pos[i][j])
        else:
            if all(f[i]<f[i+1] for i in range(r-1)): T+=1
    if T==0: return 0,T,None
    id={e:i for i,e in enumerate(E)};M=cp_model.CpModel();x=[M.NewBoolVar('') for _ in E]
    def rec(i,last,acc):
        if i==r:
            M.AddBoolOr([x[id[tuple(acc[a][j if w[a]==0 else m-1-j] for a in range(r))]] for j in range(m)]);return
        for S in combinations([p for p in pos[i] if p>last],m): rec(i+1,S[-1],acc+[S])
    rec(0,-1,[])
    M.Minimize(sum(x));s=cp_model.CpSolver();s.parameters.max_time_in_seconds=40;s.parameters.num_workers=1
    st=s.Solve(M)
    return s.ObjectiveValue(),T,(s.StatusName(st),s.BestObjectiveBound())
if __name__=="__main__":
    r=int(sys.argv[1]);m=int(sys.argv[2]);L=int(sys.argv[3]);tl=float(sys.argv[4]);random.seed(int(sys.argv[5]))
    t=time.time();n=0;bad=0
    while time.time()-t<tl:
        # biased random word: roughly sorted
        c=sorted(range(L),key=lambda i:i/L*r+random.random()*random.choice([.5,1,2,3])); c=[int(i*r/L) for i in c]
        for w in product((0,1),repeat=r-1):
            w=(0,)+w
            if all(w[i]!=w[i+1] for i in range(r-1)): continue
            v,T,st=analyse(c,r,m,w)
            if T==0: continue
            n+=1
            if v!=T:
                bad+=1
                if bad<12: print(''.join(str(x+1) for x in c),w,"min",v,"T",T,st,flush=True)
    print("r",r,"m",m,"L",L,"tested",n,"bad",bad)
