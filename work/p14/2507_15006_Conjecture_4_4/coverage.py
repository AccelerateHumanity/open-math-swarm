"""For each genus g, look for a member of the family (verified basis D) that violates Conjecture 4.4.
Bases come from an exhaustive search for k<=9 and from explicit constructions; every basis used is re-checked."""
from verify import family, invariants, bound, isbasis
import sys
best={}
def ext(D,covered):
    # D increasing with 1 in D; standard admissible-basis search: next element <= range+1
    k=len(D); r=0
    while (r+1) in covered: r+=1
    if r>best.get(k,(0,))[0]: best[k]=(r,tuple(D))
    if k==KM: return
    for x in range(D[-1]+1,r+2):
        ext(D+[x],covered|{x,2*x}|{x+d for d in D})
KM=8; ext([1],{1,2})
print("max range by k (exhaustive):",best)
# symmetric constructions for larger k: 1..a-1, multiples of a, plus top reflections
def cand(k):
    out=[]
    for a in range(2,k+1):
        b=k-(a-1)
        if b>=1: out.append((a*b+a-1,tuple(range(1,a))+tuple(a*i for i in range(1,b+1))))
    # {1..a} u {a+(a+1)i+... } u reflection : B u (s-B) type, found by brute parameters
    for a in range(1,k):
        for st in range(a+1,2*a+3):
            for c in range(1,k-2*a+1):
                e=k-2*a-c
                if e!=0: continue
                mid=[a+st*i for i in range(1,c+1)]
                top=[mid[-1]+j for j in range(1,a+1)]
                for sh in range(0,a+2):
                    D=tuple(range(1,a+1))+tuple(mid)+tuple(t+sh for t in top)
                    s=set(D)|{x+y for x in D for y in D}; r=0
                    while r+1 in s: r+=1
                    out.append((r,D))
    return max(out) if out else (0,())
for k in range(KM+1,40): best[k]=cand(k)
fails={}
for g in range(3,400):
    for k in range(1,40):
        if (g+k-2)%3: continue
        h=(g+k-2)//3
        if h<k: continue
        t=2*h-2*k+1
        if t<=bound(g): continue
        js=[j for j in best if j<=k and best[j][0]>=h]
        if not js: continue
        D=[d for d in best[min(js)][1] if d<=h]
        for x in range(1,h+1):
            if len(D)==k: break
            if x not in D: D.append(x)
        assert len(D)==k and isbasis(D,h)
        if g<=120:
            r=invariants(*family(D,h)); assert r["leaf"] and r["g"]==g and r["t"]==t
        fails[g]=(t,bound(g),k,h,sorted(D)); break
print("genera <400 >=34 not covered:",[g for g in range(34,400) if g not in fails])
for g in sorted(fails)[:12]: print(g,fails[g])
