# longest close-skew systems: W=all; pick v in W with a partner w in W, d>r; W &= ball(v). Conjecture: at most 2^r steps
import random
def test(n,r,T):
    N=1<<n;B=[sum(1<<y for y in range(N) if bin(x^y).count('1')<=r) for x in range(N)];best=0
    for _ in range(T):
        W=(1<<N)-1;k=0;V=[];X=[]
        while 1:
            c=[v for v in range(N) if W>>v&1 and W&~B[v]]
            if not c:break
            s=sorted(random.sample(c,min(len(c),random.choice([1,3,20]))),key=lambda v:-bin(W&B[v]).count('1'))
            v=s[0];F=W&~B[v];w=random.choice([y for y in range(N) if F>>y&1]);V.append(v);X.append(w);W&=B[v];k+=1
        # doubling: (v1,w1)..(vk,wk),(wk,vk)..(w1,v1) must be a skew system
        P=list(zip(V,X))+[(b,a) for a,b in reversed(list(zip(V,X)))]
        d=lambda a,b:bin(a^b).count('1')
        assert all(d(a,b)>r for a,b in P) and all(d(P[t][0],P[s][1])<=r for s in range(len(P)) for t in range(s))
        best=max(best,k)
    return best
for n,r in [(3,1),(5,1),(4,2),(6,2),(4,3),(5,3),(6,3),(7,3),(6,4),(7,4)]: print(n,r,test(n,r,150),2**r,flush=True)
