# Exact check of every inequality in the write-up for small sigma,k,w (rational arithmetic),
# and of Lemma 1/2 against brute force over all orders when sigma^k <= 6.
from fractions import Fraction as F
from itertools import product, permutations
def stats(s,k,w):
    n=w+k; T=U=UT=0; coll=0
    T=F(0);UT=F(0);U=0;Z=[0]*(w+1)
    for v in product(range(s),repeat=n):
        X=[v[i:i+k] for i in range(w+1)]
        t=len(set(X)); T+=F(1,t)
        if X[w] not in X[:w]: U+=1; UT+=F(1,t)
        for i in range(w): coll+= X[i]==X[w]
    q=s**n
    if w: assert F(coll,q)==F(w,s**k)      # P(X_i=X_j)=1/N exactly
    return T/q,F(U,q),UT/q
c=0
for s,k,wm in [(2,2,12),(2,3,12),(2,4,11),(3,2,7),(3,3,5),(4,2,5)]:
    N=s**k; S={w:stats(s,k,w) for w in range(0,wm+1)}
    for w,(T,U,UT) in S.items():
        DR=T+UT
        assert T<=F(1,w+1)+F(1,N) and U<=F(N,w+1)
        assert F(1,N)<=DR and (2-F(w,N))/(w+1)<=DR<=F(2,w+1)+F(2,N)
        for w1 in range(0,w-k+1):
            w2=w-k-w1
            assert UT<=S[w1][0]*S[w2][1]
            assert N*DR<=1+F(N,w+1)+(F(N,w1+1)+1)*F(N,w2+1); c+=1
    print(s,k,"N*DR:",[round(float(N*(a+b)),3) for a,_,b in S.values()])
# brute force over orders, with positions marked in a long cyclic-free string count
for s,k,w in [(2,2,2),(2,2,4),(2,2,6)]:
    K=list(product(range(s),repeat=k)); tot=F(0);m=0
    for p in permutations(range(len(K))):
        r=dict(zip(K,p)); g=0;m+=1
        for v in product(range(s),repeat=w+k):
            X=[r[v[i:i+k]] for i in range(w+1)]
            g+= X[0]==min(X) or X[w]<min(X[:w])
        tot+=F(g,s**(w+k))
    a=stats(s,k,w); assert tot/m==a[0]+a[2]
print("all assertions passed;",c,"split cases")
