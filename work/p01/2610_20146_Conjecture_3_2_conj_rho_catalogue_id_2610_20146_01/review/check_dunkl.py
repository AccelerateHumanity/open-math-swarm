"""Independent recheck (no Lean) of the identities used in the proof of Conjecture 3.2.
(A) Commutativity of D_v = h d_v - c sum det(s) <v,a_s>/a_s s, by coefficients in C(V)<d> x| W, evaluated
    at random points over F_p (p = 1 mod 12), for G(m,q,n).  Also w B_v w^-1 = B_{wv}.
    Control: a perturbed, non-class-function weight must fail.
(B) Step 1 on W-stable affine opens of the blow-up of C^2 for G(3,1,2):
    f_s (s(g)-g) is regular for f_s = xi(a_s)/a_s."""
import itertools, random
import sympy as sp
p=1000033
while not (sp.isprime(p) and p%12==1): p+=1
inv=lambda a: pow(a%p,p-2,p)
g0=sp.primitive_root(p); random.seed(1)
def mul(A,B): return tuple(tuple(sum(a*b for a,b in zip(r,c))%p for c in zip(*B)) for r in A)
def ap(A,v): return tuple(sum(a*b for a,b in zip(r,v))%p for r in A)
def group(m,q,n):
    z=pow(g0,(p-1)//m,p); G=[]
    for pi in itertools.permutations(range(n)):
        for e in itertools.product(range(m),repeat=n):
            if sum(e)%q==0:
                G.append(tuple(tuple(pow(z,e[i],p) if pi[i]==j else 0 for j in range(n)) for i in range(n)))
    return G
def det(A): return int(sp.Matrix(A).det())%p
def test(m,q,n,bad=False):
    G=group(m,q,n); I=tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
    invs={}
    for A in G:
        B=A
        while mul(B,A)!=I and B!=I: B=mul(B,A)
        invs[A]=I if A==I else B
    S={}
    for s in G:
        if s==I: continue
        R=[tuple((s[i][j]-I[i][j])%p for j in range(n)) for i in range(n)]
        nz=[r for r in R if any(r)]; r0=nz[0]
        if all((r0[i]*r[j]-r0[j]*r[i])%p==0 for r in nz for i in range(n) for j in range(n)): S[s]=r0
    wt={s:det(s) for s in S}
    if bad:
        k=next(iter(S)); wt[k]=(wt[k]+1)%p
    dot=lambda a,b: sum(x*y for x,y in zip(a,b))%p
    b=lambda s,v,x: wt[s]*dot(v,S[s])*inv(dot(x,S[s]))%p
    ok=True
    for _ in range(3):
        u,v,x=[tuple(random.randrange(1,p) for _ in range(n)) for _ in range(3)]
        def BB(u,v):                     # coefficients of B_u B_v at the point x
            d={}
            for s in S:
                y=ap(invs[s],x)          # (s f)(x)=f(s^-1 x)
                for t in S:
                    w=mul(s,t); d[w]=(d.get(w,0)+b(s,u,x)*b(t,v,y))%p
            return d
        P,Q=BB(u,v),BB(v,u); ok&=all((P.get(w,0)-Q.get(w,0))%p==0 for w in set(P)|set(Q))
        for s in S:                      # order h c
            su,sv=ap(s,u),ap(s,v)
            ok&=all((b(s,v,x)*(u[i]-su[i])-b(s,u,x)*(v[i]-sv[i]))%p==0 for i in range(n))
            # d_u b_s(v) = -w <v,a><u,a>/a(x)^2 is visibly symmetric in u,v
        for w in random.sample(G,min(6,len(G))):
            for s in S:
                t=mul(mul(w,s),invs[w]); ok&=b(s,v,ap(invs[w],x))==b(t,ap(w,v),x)
    return len(G),len(S),ok
for a in [(2,1,2),(3,1,1),(3,1,2),(4,2,2),(4,1,2),(1,1,3),(3,3,3),(2,1,3),(3,1,3)]:
    print("A G%s order,refl,ok ="%(a,),test(*a),"control:",test(*a,bad=True)[2])

# (B)
x,t=sp.symbols('x t'); w=(-1+sp.sqrt(3)*sp.I)/2
def cx(e): return sp.simplify(sp.expand_complex(sp.expand(e)))
allok=True; cnt=0
# coordinates X=x, Y=x t.  Reflections: swap type X->z^k Y, Y->z^-k X ; diagonal types.
refl=[]
for k in range(3):
    z=cx(w**k); refl.append((1-z*t, x, {x:z*x*t, t:cx(w**(-2*k))/t}, 'swap'))      # alpha = X - z Y
for k in (1,2):
    z=cx(w**k); refl.append((t, x, {x:x, t:z*t}, 'Y'))                               # alpha = Y
fields=[lambda f:sp.diff(f,t), lambda f:x*sp.diff(f,x), lambda f:sp.diff(f,x)]
for (l,xx,sub,ty) in refl:
    alpha=xx*l
    for F in fields:
        # local equation of the proper transform is l (x is the exceptional divisor, not a pole of f_s)
        f=F(l)/l
        for g in (x,t,x*t**2,x**2*t+t**3):
            e=sp.together(f*(g.subs(sub,simultaneous=True)-g)); 
            num,den=sp.fraction(sp.cancel(sp.expand(sp.together(e)),extension=[sp.sqrt(3),sp.I]))
            root=0 if ty=='Y' else sp.solve(l,t)[0]
            allok&= cx(den.subs(t,root))!=0; cnt+=1
print("B regular along H'_s:",allok,cnt)
