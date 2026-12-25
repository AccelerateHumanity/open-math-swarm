# Reviewer's own exact-arithmetic recheck (independent of check.py) of the finite facts in the proof.
import random
from fractions import Fraction as F
random.seed(7)
J=11; K=2**J
lg=lambda k:k.bit_length()-1
b=[None]+[k if k>=2 and 2**lg(k)==k else 2 for k in range(1,K+1)]
a=[1]
for k in range(1,K+1): a.append(a[-1]*b[k])
# n_k straight from the definition: number of elements of {r a_k} below a_k
D=sorted(r*a[k] for k in range(K) for r in range(1,b[k+1]))
assert len(set(D))==len(D)
idx={v:i for i,v in enumerate(D)}
n=[idx[a[k]] for k in range(K)]
for k in range(K):
    assert k<=n[k]<=3*k
    if k+1<K: assert n[k+1]-n[k]==b[k+1]-1
print("n_k formula and k<=n_k<=3k: ok; block share n_k-n_{k-1} over n_k at k=2^j, minimum:",
      min(F(n[2**j]-n[2**j-1],n[2**j]) for j in range(1,J)))
deep=lambda k:2**lg(k)+lg(k)<=k
run=[[k for k in range(2**j,2**(j+1)) if deep(k)] for j in range(J)]
Q=a[K]
def nrm(m,X): t=m*X%Q; return min(t,Q-t)
def pt(S): return sum(Q//a[k] for k in S)
# Lemma 1: exceptional indices of x_s are inside the claimed set, for random and extreme s
Nmax=n[2**(J-1)]
for trial in range(12):
    s=[(random.choice(r) if trial>1 else (r[0] if trial==0 else r[-1])) if r and (trial<2 or random.random()<.8) else 0 for r in run]
    X=pt([k for k in s if k])
    for M in (2,3,4):
        early=n[2**(M+1)]
        allowed={n[s[j]-t] for j in range(J) if s[j] for t in range(M+1) if 0<=s[j]-t<K}
        exc=[i for i in range(Nmax) if nrm(D[i],X)*2**M>2*Q]   # ||d_i x|| > 2*2^-M
        assert all(i<early or i in allowed for i in exc)
print("Lemma 1 exceptional sets: ok")
# Lemma 2
Y=pt([k for r in run for k in r if k%2])
for j in range(J-1):
    for l in range(2**j+j,2**(j+1)-1):
        if l%2==0: assert 4*nrm(a[l],Y)>=Q
for j in range(3,J-1):
    N=n[2**(j+1)]
    print("  j",j,"share of ||d_n y||>=1/4 below n_{2^(j+1)}:",round(sum(4*nrm(D[i],Y)>=Q for i in range(N))/N,3))
# Lemma 3(b): sum of norms <= 2*max subset-sum norm when that max <= 1/4
c=0
while c<4000:
    m=random.randint(1,7); q=10007
    t=[random.randint(-q//(random.choice([4,8,16,30])),q//random.choice([4,8,16,30])) for _ in range(m)]
    sums=[0]
    for v in t: sums+=[x+v for x in sums]
    mx=max(min(x%q,-x%q) for x in sums)
    if 4*mx<=q:
        c+=1; assert sum(min(v%q,-v%q) for v in t)<=2*mx
# Lemma 3(c): halving and run bound; integers w for which the hypothesis holds
c=0
for _ in range(4000):
    j=random.randint(2,J-1); r=run[j]
    # w = a_{r[0]-1-t} times a random integer, or multiples of a_{late}
    w=random.choice([1,-1])*random.randint(1,50)*a[random.randint(max(0,r[0]-9),r[-1])]
    th=[nrm(w,Q//a[k]) for k in r]
    if all(4*x<=Q for x in th):
        c+=1
        assert all(th[i]==2*th[i+1] for i in range(len(th)-1)) and sum(th)<=2*th[0]
print("Lemma 3 (b),(c): ok, run cases tested",c)
