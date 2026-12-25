# Numerical check of the second construction (Theorem 17 part) on [0,1]^2, finitely many stages.
import math,random
random.seed(2)
def s(c,y):                      # logit translation g_{e^c}
    return y if y in(0,1) else 1/(1+(1-y)/y*math.exp(-c))
def V(a,r,c,p): return (p[0],s(c*max(0,1-abs(p[0]-a)/r),p[1]))
def H(d,r,c,p): return (s(c*max(0,1-abs(p[1]-d)/r),p[0]),p[1])
L=lambda y:math.log(y/(1-y))
P=[(random.random(),random.random()) for _ in range(12)]
S=[(random.random(),random.random()) for _ in range(1500)]
S+=[(random.uniform(0,.2),random.uniform(0,.4)) for _ in range(300)]+[(random.uniform(.8,1),random.uniform(0,.4)) for _ in range(300)]
cur=list(S); track=list(P); n=0; ends=[]
for m in range(1,13):
    a,b,c,d=(random.uniform(.02,.98) for _ in range(4))      # u=(a,b) in U_m, v=(c,d) in V_m
    r=min([.09]+[abs(a-p[0])/2 for p in P[:m]]+[abs(d-p[1])/2 for p in P[:m]])
    lam,mu=L(d)-L(b),L(c)-L(a); K=math.ceil(m*max(abs(lam),abs(mu),1))
    steps=[lambda p:V(a,r,lam/K,p)]*K+[lambda p:H(d,r,mu/K,p)]*K+[lambda p:p]*m \
         +[lambda p:H(d,r,-mu/K,p)]*K+[lambda p:V(a,r,-lam/K,p)]*K
    u=(a,b)
    for i,f in enumerate(steps,1):
        n+=1; new=[f(p) for p in cur]
        assert max(math.dist(p,q) for p,q in zip(cur,new))<=1/m      # f_n -> id uniformly
        cur=new; track=[f(p) for p in track]; u=f(u)
        if 2*K<=i<=2*K+m: assert math.dist(u,(c,d))<1e-9             # u sits at v for m+1 times
        assert all(math.dist(track[j],P[j])<1e-9 for j in range(m))  # p_1..p_m fixed in stage m
        A=any(x<.2 and y<.4 and q[1]>.6 for (x,y),q in zip(S,cur))
        C=any(x>.8 and y<.4 and q[1]>.6 for (x,y),q in zip(S,cur))
        assert not(A and C)                                          # weak mixing fails
    assert max(math.dist(p,q) for p,q in zip(S,cur))<1e-9            # identity at end of stage
    ends.append(n)
print("all checks passed; stage ends",ends)
