"""Independent recheck for the PROOF review (does not import check.py).
A: Mullineux map from the symbol, partner built row by row from the bottom.
B: Mullineux map from crystal residue paths (good nodes) written separately.
1 A==B for all e-regular partitions, n<=NMAX, 2<=e<=n+1.
2 Lemma 2 (jump) and Lemma 1 (large hook) with A in a box of (a,c,b,d).
3 wall-crossing for all primes <=P1 with A, <=P2 with B, against the algorithm.
4 naive check of the arithmetic claims at every algorithm state."""
import sys
from math import gcd
from fractions import Fraction as F
sys.setrecursionlimit(10**6)
NMAX,BOX,P1,P2=map(int,sys.argv[1:5])
def tr(l):
    r=[]
    for j in range(l[0] if l else 0): r.append(sum(x>j for x in l))
    return tuple(r)
def strip(l,e):
    """walk the rim box by box"""
    n=len(l); take=[0]*n; i=0
    while i<n:
        j=l[i]; left=e          # a segment starts at end of row i
        while left and i<n:
            take[i]+=1; left-=1
            nxt=l[i+1] if i+1<n else 0
            if j>max(nxt,1): j-=1       # move left (stay on rim)
            else:
                i+=1                    # move down (or out of the diagram)
                if left==0: break
        else:
            if i<n: i+=1                # segment ended inside row i
    return sum(take),tuple(x-t for x,t in zip(l,take) if x>t)
def build(x,S,Atot,e):
    x=list(x)+[0]*(S-len(x)); a=[0]*S
    rem=Atot%e or e
    for i in range(S-1,-1,-1):
        if i and x[i-1]+1-x[i]<rem: a[i]=x[i-1]+1; rem-=a[i]-x[i]
        else: a[i]=x[i]+rem; rem=e
    return tuple(a)
def MA(l,e):
    st=[]
    while l:
        A,m=strip(l,e); st.append((A,A-len(l)+(A%e!=0))); l=m
    r=()
    for A,S in reversed(st):
        b=build(r,S,A,e); assert strip(b,e)==(A,r),(b,A,S,r,e); r=b
    return r
def word(l,e,res):
    """cancelled signature of residue res: reduced list, scanning rows downward;
    an addable node cancels a later (lower) removable one"""
    red=[]
    ll=list(l)+[0]
    for i,v in enumerate(ll):
        # within a row the removable (v-1) and addable (v) have different residues (e>=2)
        if v and (i+1==len(ll) or ll[i+1]<v) and (v-1-i-res)%e==0:
            if red and red[-1][0]=='+': red.pop()
            else: red.append(('-',i))
        elif (i==0 or ll[i-1]>v) and (v-i-res)%e==0: red.append(('+',i))
    return red
def path(l,e):
    l=list(l); p=[]
    while l:
        for r in range(e):
            m=[i for s,i in word(l,e,r) if s=='-']
            if m:
                l[m[-1]]-=1
                if l[-1]==0: l.pop()
                p.append(r); break
        else: raise Exception
        assert all(l.count(v)<e for v in l)
    return p[::-1]
def MB(l,e):
    m=[]
    for r in path(l,e):
        i=[i for s,i in word(m,e,-r%e) if s=='+'][0]
        if i==len(m): m.append(1)
        else: m[i]+=1
    return tuple(m)
def cross(l,e,M):
    reg=[];rho=[]
    for v in sorted(set(l),reverse=True):
        k=l.count(v); reg+=[v]*(k%e); rho+=[v]*(k//e)
    return tr(tuple(sorted(list(M(tuple(reg),e))+[v for v in tr(rho) for _ in range(e)],reverse=True)))
def parts(n,mx):
    if n==0: yield ()
    for a in range(min(n,mx),0,-1):
        for r in parts(n-a,a): yield (a,)+r
def two(a,c,b,d): return (a,)*c+((b,)*d if b else ())
cnt=0
for n in range(1,NMAX+1):
    for l in parts(n,n):
        for e in range(2,n+2):
            if max(l.count(v) for v in l)<e:
                assert MA(l,e)==MB(l,e),(l,e); cnt+=1
print("1 symbol map == good-node map,",cnt,"pairs, n<=",NMAX,flush=True)
c1=c2=0
for a in range(1,BOX+1):
  for b in range(a):
    for c in range(1,BOX+1):
      for d in range(0,BOX+1):
        l=two(a,c,b,d); e=a-b+c+d
        if e>=2:
            k,r=divmod(b,a-b)
            assert cross(l,e,MA)==two(a-b,c*(k+1)+d*k,r,c+d),(l,e); c1+=1
        if d and b:
            for e in (a+c+d,a+c+d+1,a+c+d+5): assert cross(l,e,MA)==l,(l,e); c2+=1
print("2 jump cases",c1,"fixed cases",c2,flush=True)
def farey(p):
    a,b,c,d=0,1,1,p
    while (c,d)!=(1,1):
        yield c,d
        k=(p+b)//d; a,b,c,d=c,d,k*c-a,k*d-b
def run(p,M):
    st=(1,)*p; phase=None; prev=None; steps=0
    for r,s in farey(p):
        if s==p:
            assert st==(1,)*p
            if phase: assert phase[2]==0 and phase[0]==1
            st=cross(st,s,M); assert st==(p,); phase=None; m=r; continue
        new=cross(st,s,M)
        if phase is None:
            g=s; a=g-1; phase=(a,p//a,p%a,1); assert new==two(*phase); fresh=True
        else:
            a,c,b,d=phase
            if b and s==a-b+c+d:
                k,l=divmod(b,a-b); phase=(a-b,c*(k+1)+d*k,l,c+d); assert new==two(*phase)!=st; fresh=True
            else: assert new==st; fresh=False
        if fresh:
            a,c,b,d=phase; steps+=1
            assert s==a+d<p and a*c+b*d==p and p*r==m*s+d and b<a and c>0 and d>0
            t=a-b+c+d; q,z=divmod(m*t+c+d,p); assert z==0 and q*s-r*t==1
            if b: assert t<p
        st=new
    assert st==(p,)
    return steps
pr=[p for p in range(2,max(P1,P2)+1) if all(p%q for q in range(2,int(p**.5)+1))]
T=sum(run(p,MA) for p in pr if p<=P1); print("3A primes <=",P1,"ok, algorithm states",T,flush=True)
T=sum(run(p,MB) for p in pr if p<=P2); print("3B primes <=",P2,"ok, algorithm states",T,flush=True)
