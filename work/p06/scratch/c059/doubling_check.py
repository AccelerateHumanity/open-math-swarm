# Conj 5.9 of 2611.20820 via doubling: from a close-skew system (v_i,w_i) of size k build a skew system of size 2k.
# Checks the construction on random greedy close-skew systems, and that k <= 2^r there.
import random
d=lambda a,b:bin(a^b).count("1")
random.seed(1); worst={}
for (n,r) in [(4,1),(5,2),(6,2),(6,3),(7,4),(8,3),(9,4)]:
    best=0
    for _ in range(60):
        V=[];W=[]; pts=list(range(1<<n))
        fails=0
        while fails<400:
            v=random.choice(pts)
            if any(d(v,x)>r for x in V): fails+=1; continue
            c=[w for w in random.sample(pts,min(200,len(pts))) if d(w,v)>r and all(d(w,x)<=r for x in V)]
            if not c: fails+=1; continue
            V.append(v);W.append(random.choice(c))
        k=len(V); A=V+W[::-1]; B=W+V[::-1]
        assert all(d(A[i],B[i])>r for i in range(2*k)) and all(d(B[i],A[j])<=r for i in range(2*k) for j in range(i))
        assert k<=2**r; best=max(best,k)
    print(n,r,"largest k found",best,"bound",2**r,flush=True)
