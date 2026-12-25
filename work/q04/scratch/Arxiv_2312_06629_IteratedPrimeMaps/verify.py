# independent check of witnesses with sympy
from sympy import isprime, primefactors
def phi(k,x): return x+k if isprime(x) else max(primefactors(x))
def cycle(k,p):
    x=p; seen=[x]
    for _ in range(100000):
        x=phi(k,x)
        if x==p: return seen
        seen.append(x)
    return None
first={}
for line in open('all.txt'):
    a,b=line.split('|'); t=a.split(); k=int(t[1])
    for c in t[2:]:
        L,m=map(int,c.split(':'))
        if L not in first: first[L]=(k,m)
ok=0
rows=[]
for L in range(2,115):
    k,m=first[L]; c=cycle(k,m)
    assert c is not None and len(c)==L and len(set(c))==L and isprime(m), (L,k,m)
    rows.append((L,k,m)); ok+=1
print("verified periods 2..114:",ok)
for L,k,m in rows: print(L,k,m)
# loops for k=17919
for line in open('all.txt'):
    a,b=line.split('|'); t=a.split()
    if t[1] in ('17919','14399','4479'):
        k=int(t[1]); cyc=set()
        for c in t[2:]:
            L,m=map(int,c.split(':')); s=cycle(k,m); assert s and len(s)==L; cyc.add(frozenset(s))
        print("k",k,"distinct verified loops",len(cyc))
