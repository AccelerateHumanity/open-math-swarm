# Numerical test of the finite part of Conjecture 4.9 in arXiv:2608.27541:
# T_A(s)_p = 2^d * sum_{p>m1>...>md>0, m_j = d-j+1 mod 2} prod m_j^{-s_j}  (mod p)
import sys
from sympy import primerange
def TA(s,p):
    d=len(s); inv=[0]+[pow(m,-1,p) for m in range(1,p)]
    # dynamic programming from innermost (j=d) outwards: S_j(M)=sum over m_j<M...
    # cur[m] = sum over chains m_j=m,...,m_d with parity constraints
    cur=[0]*p
    for j in range(d,0,-1):
        par=(d-j+1)%2
        e=s[j-1]
        new=[0]*p; acc=0  # acc = sum_{m<current} cur[m]
        for m in range(1,p):
            if m%2==par:
                base = 1 if j==d else acc
                new[m]=base*pow(inv[m],e,p)%p
            acc=(acc+cur[m])%p if j<d else 0
        # fix: for j<d need acc of cur over m' < m; recompute properly
        if j<d:
            new=[0]*p; acc=0
            for m in range(1,p):
                if m%2==par: new[m]=acc*pow(inv[m],e,p)%p
                acc=(acc+cur[m])%p
        cur=new
    return pow(2,d,p)*sum(cur)%p
def dual(s):
    # Hoffman dual: swap '+' and ','
    w=sum(s); P=set(); t=0
    for x in s[:-1]: t+=x; P.add(t)
    Q=[i for i in range(1,w) if i not in P]
    out=[];prev=0
    for q in Q+[w]: out.append(q-prev); prev=q
    return tuple(out)
tests=[]
for k in (1,3,5):
    for l in range(1,k+1,2):
        tests.append(tuple([1]*l+[3]+[1]*(k-l)))
for k in (1,2,3): tests.append(tuple([1,3]*k+[1,1]))
for n in (2,3,4):
    for k in (1,2,3): tests.append((n,)+(1,)*k)
ps=list(primerange(11,80))
for s in tests:
    sd=dual(s); sr=tuple(reversed(sd))
    a=[TA(s,p) for p in ps]; b=[TA(sd,p) for p in ps]; c=[TA(sr,p) for p in ps]
    print(s,'dual',sd, 'T(s)=T(dual):',a==b, ' T(s)=T(rev dual):',a==c, a[:4],b[:4],c[:4])
