# independent check of the lemmas; brute-force definition of Box(2143) by quadruples
from itertools import permutations,combinations
def box(s):
    n=len(s)
    for i,j,k,l in combinations(range(n),4):
        if s[j]<s[i]<s[l]<s[k] and not any(s[j]<s[t]<s[k] for t in range(i+1,l) if t not in(j,k)): return True
    return False
def J(p,r):
    o=[]
    for i in range(len(p)):
        o.append(2*p[i]-1)
        if i<len(r): o.append(2*r[i])
    return tuple(o)
def isJ(s): return sorted(s)==list(range(1,len(s)+1)) and all((x-i)%2==1 for i,x in enumerate(s))
W={1:[(1,)]}
for m in range(2,6): W[m]=[s for p in permutations(range(1,m+1)) for r in permutations(range(1,m)) for s in [J(p,r)] if not box(s)]
print({m:len(W[m]) for m in W})
osum=lambda a,b:a+(len(a)+1,)+tuple(x+len(a)+1 for x in b)
ssum=lambda a,b:tuple(x+len(b)+1 for x in a)+(len(b)+1,)+b
n=0
for i in range(1,5):
    for j in range(1,6-i):
        for a in W[i]:
            for b in W[j]:
                for f in(osum,ssum):
                    s=f(a,b); assert isJ(s) and not box(s); n+=1
print('sum/skew-sum checked',n)
def infl(s,pos,B):
    x=s[pos];d=len(B)-1
    return tuple(y+d if y>x else y for y in s[:pos])+tuple(b+x-1 for b in B)+tuple(y+d if y>x else y for y in s[pos+1:])
n=0;Bs=[(1,2,3)]+[osum(osum((1,),t),(1,)) for k in(1,2,3) for t in W[k]]
for m in(1,2,3,4):
    for s in W[m]:
        for pos in range(0,len(s),2):
            for B in Bs:
                t=infl(s,pos,B); assert isJ(t) and not box(t); n+=1
print('inflations checked',n)
n=0
for m in range(1,7):
    for p in permutations(range(1,m+1)):
        if box(p): continue
        a=J(p+(m+1,),p); b=J((1,)+tuple(x+1 for x in p),p); assert isJ(a) and isJ(b) and not box(a) and not box(b); n+=1
print('pi+1 and 1+pi checked',n)
for m in range(1,5):
    for s in W[m]:
        inv=[0]*len(s)
        for i,x in enumerate(s): inv[x-1]=i+1
        rc=tuple(len(s)+1-x for x in reversed(s)); assert isJ(inv) and not box(inv) and isJ(rc) and not box(rc)
print('symmetries checked')
