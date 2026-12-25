# Independent check of the literal Lean definitions: decode the tables in solution.lean itself.
import re,os
from math import gcd
H=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
s=open(H+'/solution.lean').read()
def lam(v,x,y):
    d=abs(x-y); return min(d,v-d)
tot=0
for v in (47,49,59):
    body=re.search(r'def table%d : List \(List ℕ\) := \[(.*?)\]\]'%v,s,re.S).group(1)
    rows=[[int(t) for t in re.findall(r'\d+',r)] for r in body.split(']')]
    seen=set()
    for b,r in enumerate(rows,1):
        for c,code in enumerate(r,1):
            p=[0]
            for _ in range(v-1):
                code,d=divmod(code,6); p.append((p[-1]+[1,6,18,-1,-6,-18][d])%v)
            assert sorted(p)==list(range(v))
            L=[lam(v,x,y) for x,y in zip(p,p[1:])]
            a=v-1-b-c
            assert a>=1 and sorted(L)==[1]*a+[6]*b+[18]*c
            seen.add((a,b,c))
    want={(a,b,v-1-a-b) for a in range(1,v) for b in range(1,v-1-a)}
    assert seen==want
    assert all(gcd(x,v)==1 and x<=v//2 for x in (1,6,18))
    tot+=len(seen); print(v,len(seen))
print('all',tot,'verified')
