# Literal transcription of the Lean definitions (Chosen/marked/expDensity), exact arithmetic, against the
# paper's gamechanger/Lemma 1-2 formula; then a Monte Carlo look at N*DR for w=2KN+k (sigma=2).
from fractions import Fraction as F
from itertools import product, permutations
import random
def marked(r,s,k,w):
    n=len(s); M=set()
    for i in range(n):
        for a in range(n):
            if a+w+k<=n+1 and a<=i<a+w:
                R=lambda j:r[s[j:j+k]]
                if all(R(i)<R(j) for j in range(a,i)) and all(R(i)<=R(j) for j in range(i,a+w)): M.add(i);break
    return len(M)
def lemma(sg,k,w):
    t=F(0)
    for v in product(range(sg),repeat=w+k):
        X=[v[i:i+k] for i in range(w+1)]
        t+=F(1+(X[w] not in X[:w]),len(set(X)))
    return t/sg**(w+k)
for sg,k,w,ns in [(2,1,2,(4,6,8)),(2,2,2,(5,7)),(2,2,3,(6,8)),(3,1,2,(4,6))]:
    K=list(product(range(sg),repeat=k)); D=lemma(sg,k,w)
    for n in ns:
        tot=F(0);c=0
        for p in permutations(range(len(K))):
            c+=1;r=dict(zip(K,p))
            tot+=sum(marked(r,s,k,w) for s in product(range(sg),repeat=n))
        e=tot/c/sg**n
        # first window marks 1, each of the other m-1 window steps marks a new position w.p. D
        m=n-w-k+2
        assert e==1+(m-1)*D,(sg,k,w,n,e,D)
    print("ok",sg,k,w,"DR=",D)
random.seed(1)
for k in (6,9):
    N=2**k
    for K in (1,2,4):
        w=2*K*N+k; T=3000 if k==6 else 600; x=0
        for _ in range(T):
            b=random.getrandbits(w+k); S={(b>>i)&(N-1) for i in range(1,w+1)}; l=b&(N-1)
            x+=(1 if l in S else 2)/len(S|{l})
        print("k",k,"K",K,"N*DR~",round(N*x/T,4),"bound",1+3/K,"w/(N k ln2)=",round(w/(N*k*.693),2))
