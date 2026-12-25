"""(1) multiplicity inequalities implied by Lemmas A and C, m=4,5;  (2) finite combinatorics of the induction, m=4..8."""
import sys; sys.setrecursionlimit(10000)
from collections import Counter
from chars import split,parts
import itertools
def conj(l): return tuple(sum(1 for x in l if x>i) for i in range(l[0])) if l else ()
def rem(l,k):  # nu with l/nu a horizontal k-strip
    r=[range((l[i+1] if i+1<len(l) else 0),l[i]+1) for i in range(len(l))]
    n=sum(l)-k
    return [tuple(x for x in v if x) for v in itertools.product(*r) if sum(v)==n]
def dom(a,b): # a dominates b
    s=t=0
    for i in range(max(len(a),len(b))):
        s+=a[i] if i<len(a) else 0; t+=b[i] if i<len(b) else 0
        if s<t: return False
    return True
stair=lambda m: tuple(range(m,0,-1)); N=lambda m:m*(m+1)//2
T3={(4,2):1,(4,1,1):1,(3,3):1,(3,2,1):2,(3,1,1,1):1,(2,2,2):1,(2,2,1,1):1}
def part1(M):
    prev=split(stair(3)); t=dict(T3)
    for m in range(4,M+1):
        cur=split(stair(m)); P=list(parts(N(m)))
        t={l:sum(t.get(n,0) for n in rem(l,m)) for l in P}
        bad=[l for l in P if any(cur[l][i]<sum(prev[n][i] for n in rem(l,m)) for i in(0,1))] if m==4 else "skipped (needs W_4)"
        bad2=[l for l in P if min(cur[conj(l)])<t[l]]
        tight=sum(1 for l in P if min(cur[conj(l)])==t[l]>0)
        print("m",m,"Lemma A violations",bad,"Lemma C violations",bad2,"tight cases",tight)
        prev=cur
part1(5)
def cuts2(l,m): # eta with |l/eta|=2m-1, columns of l/eta of height <=4 (equivalent: some nu with <=4 rows)
    k=2*m-1; r=[]
    def go(i,left,v):
        if i==len(l):
            if left==0: r.append(tuple(x for x in v if x))
            return
        lo=l[i+4] if i+4<len(l) else 0
        for x in range(min(l[i],v[-1] if v else l[i]),lo-1,-1):
            if l[i]-x<=left: go(i+1,left-(l[i]-x),v+[x])
    go(0,k,[]); return r
G={3:{(4,1,1),(3,3),(3,2,1),(3,1,1,1),(2,2,1,1),(2,1,1,1,1)}}
reach=set(T3)
for m in range(4,9):
    n=N(m); P=list(parts(n))
    reach={l for l in P if any(v in reach for v in rem(l,m))}
    tall={conj(l) for l in reach}|{(2,)+(1,)*(n-2)}
    g=set(tall)
    for l in P:
        if l in g: continue
        if l[0]>=m and any(e in G[m-1] for e in rem(l,m)): g.add(l)
        elif m>=5 and any(e in G[m-2] for e in cuts2(l,m)): g.add(l)
    G[m]=g
    print("m",m,"not covered:",[l for l in P if l not in g],
      "| dominated by rho but not in tall:",[l for l in P if dom(stair(m),l) and l not in tall])
