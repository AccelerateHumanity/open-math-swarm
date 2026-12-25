# (L) literal transcription of the Lean definitions; (P) independent transcription of the paper's text.
from fractions import Fraction as F
from math import ceil
# ---- L: multisets as sorted tuples
def blocks(s):
    out=[]
    while s:
        t=max(s); out.append([x for x in s if x==t or x+2==t]); s=[x for x in s if not(x==t or x+2==t)]
    return out
def weight(B): return 1 if all(x==1 for x in B) else 2
def bo(s): return sum(map(weight,blocks(s)))
def tauB(B):
    B=list(B)
    if all(x==1 for x in B):
        if 1 in B: B.remove(1)
        return B
    t=max(B); B.remove(t); return [max(t-2,0)]+B
def tau(s): return [x for B in blocks(s) for x in tauB(B)]
def phiL(s):
    k=bo(s); seq=[]
    while s: seq.append(bo(s)); s=tau(s)
    return [sum(1 for v in seq if i+1<=v) for i in range(k)], seq
def part(p,i):
    a=max(i-1,0); return p[a] if a<len(p) else 0
def diff(p,i): return max(part(p,i)-part(p,i+1),0)
def lhl(p):
    N=0
    while True:
        if len(p)<=N and all(F(part(p,i+1),N-i)<=F(part(p,i),N-i+1) for i in range(1,N)): return N
        N+=1
def posL(p):
    l=lhl(p)
    A=[j for j in range(1,len(p)+1) if (ceil(F(part(p,j),diff(p,j))) if diff(p,j) else 0)+j-1==l]
    rem={j:part(p,j)-(l-j)*diff(p,j) for j in A}
    return min(j for j in A if all(rem[i]<=rem[j] for i in A)), l, rem
def rL(p):
    j,l,rem=posL(p); m=diff(p,j); a=part(p,j)%m; r=m if a==0 else a
    assert r==rem[j]; return r
# ---- P: frequency dictionaries, gap-free sequence, conjugate, Theorem 4.2 formula
def phiP(f):
    f=dict(f); s=[]
    while any(f.values()):
        g=dict(f); w=0; t=max(x for x in f if f[x])
        while t>=1:
            if f.get(t,0):
                if t==1: w+=1; g[1]-=1
                else: w+=2; g[t]-=1; g[t-2]=g.get(t-2,0)+1
                t-=4
            else: t-=2
        s.append(w); f=g
    assert all(0<=a-b<=1 for a,b in zip(s,s[1:])) and s[-1]==1
    return [sum(v>=i for v in s) for i in range(1,s[0]+1)]
def rP(p):
    p0=p+[0]; k=len(p); m=[p0[i]-p0[i+1] for i in range(k)]
    c=[-(-p[i]//m[i])+i for i in range(k)]; l=max(c)
    best=None
    for i in range(k):
        if c[i]==l:
            r=p[i]-(l-i-1)*m[i]; assert 1<=r<=m[i]
            if best is None or r>best[1]: best=(i+1,r)
    return best[0],l,best[1]
def ex(f): return [t for t,c in f.items() for _ in range(c)]
fig=[({9:1,7:2,5:7,3:2,1:8},[32,22,13,4,1],4,1),({11:2,9:1,7:2,5:7,3:1,1:10},[36,26,17,8,5,1],4,2),
({17:3,15:4,13:5,11:3,9:2,7:1},[73,64,39,33,14,11],3,3),({17:4,15:3,13:6,11:2,9:3},[74,65,40,34,15,12],3,4),
({17:5,15:4,11:4,9:2,5:3},[77,68,34,28,9,6],1,5),({19:6,17:2,11:6,3:1,1:1},[78,70,36,30,3,1],1,6),
({19:7,17:2,9:6,5:1,3:1,1:1},[88,79,30,24,5,3,1],1,7),({21:8,17:9,7:6,5:3,1:1},[97,88,72,64,33,24,1],3,8)]
for f,p,j,r in fig:
    q=phiL(ex(f))[0]
    print(sorted(f.items())[::-1],q,posL(q)[0],rL(q),"MATCH" if (q,posL(q)[0],rL(q))==(p,j,r) else "DIFFERS from paper %s"%((p,j,r),))
assert phiL(ex({9:3,7:1,3:2,1:4}))==([19,15,8,2],[4,4]+[3]*6+[2]*7+[1]*4)
assert bo(ex({25:2,23:7,21:5,17:4,15:1,11:1,9:6,5:3,3:1,1:6}))==11
assert bo(ex({23:4,17:2,15:5,11:3,7:1,5:6,3:5,1:2}))==10
assert phiL(ex({11:4,5:3,3:1,1:5}))[0]==[24,20,13,7,3]
assert lhl([5,4,1])==5 and lhl([6,2,1])==3 and lhl([7,5,4,1])==6
assert posL([74,65,40,34,24,19])[:2]==(3,9)
def odds(n,m):
    if n==0: yield []; return
    for t in range(min(n,m)-(min(n,m)%2==0),0,-2):
        for r in odds(n-t,t): yield [t]+r
tot=0
for n in range(1,41):
    seen=set()
    for s in odds(n,n):
        p,_=phiL(s); f={x:s.count(x) for x in set(s)}
        assert p==phiP(f) and sum(p)==n and all(a>b for a,b in zip(p,p[1:])) and tuple(p) not in seen
        seen.add(tuple(p)); j,l,_=posL(p); r=rL(p)
        assert (j,l,r)==rP(p)
        assert r==s.count(max(s)) and 2*l==max(s)+1,(s,p); tot+=1
print("all odd partitions 1<=n<=40:",tot,"cases ok; n=1:",phiL([1])[0],rL([1]))
