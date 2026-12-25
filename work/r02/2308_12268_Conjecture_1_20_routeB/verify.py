"""Checks for writeup.md.
(1) slice structure: colouring rule, region shape, 'box in slice => P-clique', sum of box counts = C(n-r(m-1),r)
(2) stack lemma: exact maximum by CP-SAT on random stack regions
(3) invariance of the number of N-fillings under moving a column (small regions, brute force)
(4) Theorem: exact optimum over whole K_n^(r) for some covered patterns by CP-SAT"""
import random
from itertools import product,combinations
from math import comb
from ortools.sat.python import cp_model
def colour(sg):
    r=len(sg);k=[0]*r
    for i in range(r):
        if i>0 and sg[i]>0 and sg[i-1]>0:k[i]=1
        if i<r-1 and sg[i]<0 and sg[i+1]<0:k[i]=1
    return k
def covered(sg):return not any(sg[i]==sg[i+1]==sg[i+2] for i in range(len(sg)-2))
def isclique(es,sg):
    r=len(sg)
    for i in range(r):
        v=[e[i] for e in es]
        if any((v[k+1]-v[k])*sg[i]<=0 for k in range(len(v)-1)):return False
    return all(max(e[i] for e in es)<min(e[i+1] for e in es) for i in range(r-1))
def check_slices(n,sg,m):
    r=len(sg);k=colour(sg);X=set(combinations(range(1,n+1),r));seen=set();tot=0;boxes=0
    pt=lambda x,s,t:tuple(x[i]+sg[i]*(t if k[i] else s) for i in range(r))
    two=any(k)
    for x in X:
        if x in seen:continue
        A={(s,t):pt(x,s,t) for s in range(-n,n+1) for t in (range(-n,n+1) if two else [0]) if pt(x,s,t) in X}
        assert not seen&set(A.values());seen|=set(A.values())
        if two:
            rows={}
            for s,t in A:rows.setdefault(s,set()).add(t)
            ss=sorted(rows);assert ss==list(range(ss[0],ss[-1]+1))
            for s in ss:assert max(rows[s])-min(rows[s])+1==len(rows[s])
            for a,b in zip(ss,ss[1:]):assert rows[b]<=rows[a]
            for s,t in A:
                if all((s+a,t+b) in A for a in range(m) for b in range(m)):boxes+=1
            L=list(A)
            for ch in combinations(sorted(L),m) if len(L)<=40 and m<=3 else []:
                if all(ch[i][0]<ch[i+1][0] and ch[i][1]<ch[i+1][1] for i in range(m-1)):
                    if all((s,t) in A for s in range(ch[0][0],ch[-1][0]+1) for t in range(ch[0][1],ch[-1][1]+1)):
                        assert isclique([A[c] for c in ch],sg)
        else:
            boxes+=sum(all((s+a,0) in A for a in range(m)) for s,_ in A)
            L=sorted(A);assert [s for s,_ in L]==list(range(L[0][0],L[-1][0]+1));assert isclique([A[c] for c in L],sg)
    assert boxes==comb(max(n-r*(m-1),0),r),(n,sg,m,boxes)
def solve(cells,sets,m):
    M=cp_model.CpModel();v={c:M.NewBoolVar(str(c)) for c in cells}
    for S in sets:M.Add(sum(v[c] for c in S)<=m-1)
    M.Maximize(sum(v.values()));s=cp_model.CpSolver();s.parameters.max_time_in_seconds=120;s.parameters.num_workers=2
    st=s.Solve(M);return int(s.ObjectiveValue()),st==cp_model.OPTIMAL
def stack(J,m): # J list of (l,r) nested decreasing
    cells=[(s,t) for s,(l,r) in enumerate(J) for t in range(l,r+1)];C=set(cells);sets=[]
    for rows in combinations(range(len(J)),m):
        l,r=J[rows[-1]]
        for cols in combinations(range(l,r+1),m):sets.append(list(zip(rows,cols)))
    return cells,sets,sum(max(J[i][1]-J[i][0]+1-m+1,0) for i in range(m-1,len(J)))
def fillings(J,m,d):
    cells,sets,_=stack(J,m);sets=[frozenset(S) for S in sets];cnt=[0]*(d+1)
    for q in range(1,d+1):
        for F in combinations(cells,q):
            f=set(F)
            if not any(S<=f for S in sets):
                for dd in range(q,d+1):cnt[dd]+=comb(dd-1,q-1)
    return cnt
def randstack(T,w):
    l,r=0,w-1;J=[]
    for _ in range(T):
        J.append((l,r))
        if random.random()<.5 and l<r:l+=1
        if random.random()<.4 and l<r:r-=1
    return J
if __name__=="__main__":
    random.seed(1)
    for r,ns,ms in [(1,[4,7],[2,3]),(2,[7,9],[2,3]),(3,[8,11],[2,3]),(4,[9,11],[2]),(5,[11],[2]),(4,[13],[3])]:
        for sg in product([1,-1],repeat=r):
            if covered(sg):
                for n in ns:
                    for m in ms:check_slices(n,sg,m)
    print("slices ok",flush=True)
    for _ in range(60):
        J=randstack(random.randint(4,8),random.randint(4,9));m=random.choice([2,3,4])
        c,S,b=stack(J,m);v,o=solve(c,S,m);assert o and v==len(c)-b,(J,m,v,len(c)-b)
    print("stack lemma ok",flush=True)
    for _ in range(12):
        J=randstack(4,4);m=2
        L=[(0,b-a) for a,b in J]
        assert fillings(J,m,5)==fillings(L,m,5),J
    print("N-filling invariance ok",flush=True)
    for sg,m,n in [((1,1,-1),3,12),((1,1,-1),4,14),((1,1,-1,-1),3,14),((1,1,-1,1),3,14),((1,1,-1,1,1),2,13),((-1,-1,1,-1),3,14)]:
        r=len(sg);sets=[[tuple(Q[i*m+(k if sg[i]>0 else m-1-k)] for i in range(r)) for k in range(m)] for Q in combinations(range(n),r*m)]
        v,o=solve(list(combinations(range(n),r)),sets,m);print(sg,"m",m,"n",n,"max",v,"formula",comb(n,r)-comb(n-r*(m-1),r),"optimal" if o else "NOT proved optimal",flush=True)
