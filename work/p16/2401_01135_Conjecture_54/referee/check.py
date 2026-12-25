# Independent referee check: point incidence per weight class for C_f and weight-3 dual words.
import itertools, cmath, sys
from collections import Counter
def field(p,e,mod):  # mod: monic poly coeffs low->high length e+1
    q=p**e
    def tov(n): return [(n//p**i)%p for i in range(e)]
    def ton(v): return sum(c*p**i for i,c in enumerate(v))
    def mul(a,b):
        A,B=tov(a),tov(b); r=[0]*(2*e)
        for i in range(e):
            for j in range(e): r[i+j]=(r[i+j]+A[i]*B[j])%p
        for k in range(2*e-1,e-1,-1):
            c=r[k]
            if c:
                for i in range(e+1): r[k-e+i]=(r[k-e+i]-c*mod[i])%p
        return ton(r[:e])
    def add(a,b): return ton([(x+y)%p for x,y in zip(tov(a),tov(b))])
    M=[[mul(a,b) for b in range(q)] for a in range(q)]
    def pw(a,n):
        r=1
        while n:
            if n&1: r=M[r][a]
            a=M[a][a]; n>>=1
        return r
    def tr(a):
        s=0; x=a
        for _ in range(e): s=add(s,x); x=pw(x,p)
        return tov(s)[0]
    T=[tr(a) for a in range(q)]
    return q,M,pw,T,add
def run(p,e,mod,fname,fx):
    q,M,pw,T,add=field(p,e,mod)
    f=[fx(x,M,pw,T,add)%p for x in range(q)]
    z=cmath.exp(2j*cmath.pi/p)
    ab=set(round(abs(sum(z**((f[x]-T[M[b][x]])%p) for x in range(q))),6) for b in range(q))
    assert ab=={round(p**(e/2),6)}, ("not bent",ab)
    tb=[[T[M[b][x]] for x in range(q)] for b in range(q)]
    inc={}
    for a in range(p):
        for b in range(q):
            for c in range(p):
                w=[(a*f[x]+tb[b][x]+c)%p for x in range(q)]
                wt=sum(1 for v in w if v)
                if wt==0: continue
                d=inc.setdefault(wt,[0]*q)
                for x in range(q):
                    if w[x]: d[x]+=1
    ok=all(len(set(v))==1 for v in inc.values())
    dmin=min(inc)
    # generator columns over F_p: (f(x), coords of x, 1)
    def tov(n): return [(n//p**i)%p for i in range(e)]
    cols=[tuple([f[x]]+[T[M[b][x]] for b in [p**i for i in range(e)]]+[1]) for x in range(q)]
    # weight-3 dual words: triples with columns dependent with all coeffs nonzero
    d3=[0]*q; n3=0
    for i,j,k in itertools.combinations(range(q),3):
        found=0
        for a2 in range(1,p):
            for a3 in range(1,p):
                if all((cols[i][t]+a2*cols[j][t]+a3*cols[k][t])%p==0 for t in range(e+2)): found+=1
        if found:
            n3+=found*(p-1)
            for t in (i,j,k): d3[t]+=found
    print(p,e,fname,"Cf all weight classes const:",ok,"dmin",dmin,"blocks/pt",inc[dmin][0]//(p-1),
          "| dual wt3 blocks/pt",set(d3),"total wt3 words",n3,flush=True)
    return ok and len(set(d3))==1
allok=True
x2=lambda x,M,pw,T,add: T[M[x][x]]
mods={(3,2):[2,2,1],(3,3):[1,2,0,1],(3,4):[2,0,0,1,1],(5,2):[2,1,1],(7,2):[3,1,1]}
mods2={(5,2):[2,1,1]}
for (p,e),m in mods.items():
    allok&=run(p,e,m,"Tr(x^2)",x2)
    # non-RF bent: shifted + linear + constant
    allok&=run(p,e,m,"Tr((x+1)^2)+Tr(x)+1",lambda x,M,pw,T,add,p=p: T[M[add(x,1)][add(x,1)]]+T[x]+1)
    if p==3 and e==4:
        allok&=run(p,e,m,"CM k=3 Tr(x^14)",lambda x,M,pw,T,add: T[pw(x,14)])
# Example 53: p=3,e=4, f=Tr(x^(p^3+p^2-p+1)+x^2)
allok&=run(3,4,mods[(3,4)],"Ex53",lambda x,M,pw,T,add: T[add(pw(x,27+9-3+1),M[x][x])])
print("ALLOK" if allok else "FAIL")
# also nonsquare multiple for e=2 to hit excluded case
allok2=True
for (p,e,m) in [(3,2,[2,2,1]),(5,2,[2,1,1]),(7,2,[3,1,1])]:
    allok2&=run(p,e,m,"Tr(w x^2), w=X",lambda x,M,pw,T,add,p=p: T[M[p][M[x][x]]])
print("ALLOK2" if allok2 else "FAIL2")
