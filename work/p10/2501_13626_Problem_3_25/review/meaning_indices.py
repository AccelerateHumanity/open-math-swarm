# Compare the literal Lean definitions (enumeration from 0) with the paper's Remark 2.4 / Definition 2.5
# (enumeration from n_0 = 1), for the counterexample and for random arithmetic sequences.
import random
def test(b):                      # b[k] = ratio b_k, k>=1
    K=len(b)-1; a=[1]
    for k in range(1,K+1): a.append(a[-1]*b[k])
    S=sorted({r*a[k] for k in range(K) for r in range(1,b[k+1])}|{a[K]})
    pos={v:i for i,v in enumerate(S)}      # 0-based, as Nat.nth
    n0=[pos[x] for x in a]
    n1=[1]                                 # paper: n_0=1, n_{k+1}-n_k=b_{k+1}-1
    for k in range(K): n1.append(n1[-1]+b[k+1]-1)
    assert [x+1 for x in n0]==n1
    for k in range(K):
        for r in range(1,b[k+1]): assert S[n0[k]+r-1]==r*a[k]
    for k in range(1,K+1): # block k in L: shift by one, never truncated or empty
        assert n0[k]>=1 and [i+1 for i in range(n0[k-1],n0[k])]==list(range(n1[k-1],n1[k]))
    return n0
ex=[0]+[k if k>=2 and k&(k-1)==0 else 2 for k in range(1,1025)]
n=test(ex)
for k in (4,16,64,256,1024): print(k,n[k],(n[k]-n[k-1])/n[k])
random.seed(1)
for _ in range(300): test([0]+[random.randint(2,9) for _ in range(random.randint(1,40))])
print("ok")
