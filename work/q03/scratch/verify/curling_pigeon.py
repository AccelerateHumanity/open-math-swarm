# sanity check of the two combinatorial steps in the 0912.2382 theorem, on random words (no orbit needed)
import random
def per(w,a,b,p): return all(w[i]==w[i+p] for i in range(a,b-p))
def cn(w):
    n=len(w);best=1
    for p in range(1,n//2+1):
        k=1
        while (k+1)*p<=n and w[n-(k+1)*p:n-k*p]==w[n-p:]: k+=1
        best=max(best,k)
    return best
random.seed(1);N=0
for _ in range(4000):
    c=random.choice([3,4]);R=random.randint(1,4);q=random.randint(R,8)
    Q=[random.choice([2,3]) for _ in range(q)]
    d=random.randint(0,6) # first root of period q' = Q^c + filler + last R letters of Q
    Q2=Q*c+[random.choice([2,3]) for _ in range(d)]+Q[q-R:]
    q2=len(Q2); assert q2>=2*q
    w=[random.choice([2,3]) for _ in range(random.randint(0,3))]; s=len(w); w+=Q2*c
    assert per(w,s+q2-R,s+q2+c*q,q)
    for g in range(s+q2+c*q-R,s+q2+c*q+1): assert cn(w[:g])>=c
    N+=1
print("pigeonhole step ok",N)
def A(m,n):
    x=[]
    for i in range(n): x.append(max(m,cn(x)) if x else m)
    return x
a=A(2,60);print(a.index(4)+1); b=A(3,350);print(b.index(5)+1)
