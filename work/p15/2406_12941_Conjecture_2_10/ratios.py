import sys
from fractions import Fraction as F
src=open('perA.py').read().split("seen=set()")[0]
exec(src)
K=int(sys.argv[4])
A_=defaultdict(dict)
def rec(sch,cur):
    if sch and len(sch)>K:
        for k in range(K,K+1):
            M=defaultdict(int)
            for st,w in cur.items():
                if len(st)>k: M[st[len(st)-k-1:]]+=w
            for A in set(st[1:] for st in M):
                fr=[x for x in range(1,n+1) if x not in A];prev=0;a=[]
                for x in fr: a.append((x-prev)*M.get((x,)+A,0));prev=x
                A_[A][sch]=a
    if len(sch)<PL:
        for t in range((sch[-1]+1 if sch else 0)+1):
            if sch and t==0: continue
            tr=defaultdict(int)
            for st,w in cur.items(): tr[st[len(st)-t:]]+=w
            nx=step(tr)
            if nx: rec(sch+(t,),nx)
rec((),{():1})
futs=list(fut(K))
for A in sorted(A_):
    fr=[x for x in range(1,n+1) if x not in A]
    lo=[min((F(a[i+1],a[i]) for a in A_[A].values() if a[i]),default=None) for i in range(len(fr)-1)]
    B=[[Phi(A+(x,),f) for x in fr] for f in futs]
    hi=[max((F(b[i+1],b[i]) for b in B if b[i]),default=None) for i in range(len(fr)-1)]
    # sup of sum_{j>i} style not shown
    print(A,fr,"min a_{i+1}/a_i",*lo,"| max b_{i+1}/b_i",*[f"{float(h):.3f}" for h in hi])
