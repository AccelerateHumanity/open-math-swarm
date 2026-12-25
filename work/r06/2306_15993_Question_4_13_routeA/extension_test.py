# One-point extension test: D peak-pit on [n], Q' an order on [n]\{z} with D_{-z}+Q' peak-pit.
# Is there Q extending Q' with D+Q peak-pit?  Random D.
import random,sys
from itertools import combinations,permutations
n=int(sys.argv[1]); trials=int(sys.argv[2]); random.seed(int(sys.argv[3]))
P=list(permutations(range(n)))
def tb(p,t):
    q=[x for x in p if x in t]; return q[0],q[2]
T=list(combinations(range(n),3))
def ok(state,p):
    for t in T:
        a,b=tb(p,t); s=state[t]
        if len(s[0]|{a})==3 and len(s[1]|{b})==3: return False
    return True
z=n-1
Q1=list(permutations(range(n-1)))
bad=0
for tr in range(trials):
    m=random.randint(2,8); st={t:(set(),set()) for t in T}; D=[]
    for p in random.sample(P,min(len(P),60)):
        if len(D)<m and ok(st,p):
            D.append(p)
            for t in T:
                a,b=tb(p,t); st[t][0].add(a); st[t][1].add(b)
    for q in random.sample(Q1,min(len(Q1),24)):
        good=True
        for t in T:
            if z in t: continue
            a,b=tb(q,t); s=st[t]
            if len(s[0]|{a})==3 and len(s[1]|{b})==3: good=False;break
        if not good: continue
        if not any(ok(st,q[:i]+(z,)+q[i:]) for i in range(n)):
            bad+=1
            if bad<4: print("FAIL",D,q)
print(n,trials,"bad",bad)
