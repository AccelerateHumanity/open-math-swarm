"""Exact checks for Conjecture 8.2 of arXiv:2605.26916.  Needs sympy.
(a) running example of the paper: 92 points, 18 maximal ones, printed M-triangle and transmuted matrix;
(b) all labelled preorders on n<=4 points: Moebius function computed from its recursion,
    the paper's identity checked as an identity of polynomials;
(c) the key lemma sum_{e: a+1_e in P}(1-a_e) = n-|a| for all a in P (also random preorders, n=5,6)."""
import itertools, random
import sympy as sp
x,y=sp.symbols('x y')
def ideals(n,le):
    return [I for r in range(1,n+1) for I in itertools.combinations(range(n),r)
            if all(a in I for b in I for a in range(n) if le[a][b])]
def points(n,le):
    J=ideals(n,le)
    return [a for a in itertools.product(range(n+1),repeat=n)
            if sum(a)<=n and all(sum(a[i] for i in I)<=len(I) for I in J)]
def Mcoef(P):
    c={}
    leq=lambda a,b: all(p<=q for p,q in zip(a,b))
    S=sorted(P,key=sum)
    for a in S:
        mu={}
        for b in S:
            if leq(a,b):
                mu[b]=1 if a==b else -sum(v for d,v in mu.items() if leq(d,b))
                k=(sum(a),sum(b)); c[k]=c.get(k,0)+mu[b]
    return {k:v for k,v in c.items() if v}
def transmute(c):
    f=sum(v*((1-y)**i)*(1-x*y)**(j-i) for (i,j),v in c.items())
    return sp.Poly(sp.expand(f),x,y)
def conj(c,n):
    d=transmute(c).as_dict()
    return all(0<=i<=n and 0<=j<=n and d.get((n-j,n-i),0)==v for (i,j),v in d.items())
def lemma(n,P):
    S=set(P)
    return all(sum(1-a[e] for e in range(n) if a[:e]+(a[e]+1,)+a[e+1:] in S)==n-sum(a) for a in P)
def closure(n,rel):
    le=[[i==j or (i,j) in rel for j in range(n)] for i in range(n)]
    for k in range(n):
        for i in range(n):
            for j in range(n):
                le[i][j]=le[i][j] or (le[i][k] and le[k][j])
    return le
if __name__=="__main__":
    # a=0,b=1,c=2,d=3,e=4 : a~c, a<e, b<e, b<d
    le=closure(5,{(0,2),(2,0),(0,4),(1,4),(1,3)})
    P=points(5,le); c=Mcoef(P)
    print(len(P),sum(sum(p)==5 for p in P),conj(c,5),lemma(5,P))
    for M in (c,transmute(c).as_dict()):
        for j in range(5,-1,-1): print([int(M.get((i,j),0)) for i in range(6)])
    for n in range(1,5):
        seen=set(); pairs=[(i,j) for i in range(n) for j in range(n) if i!=j]
        for r in range(len(pairs)+1):
            for rel in itertools.combinations(pairs,r):
                s=set(rel); le=closure(n,s)
                if sum(map(sum,le))==n+len(s): seen.add(tuple(map(tuple,le)))
        ok=all((lambda P: lemma(n,P) and conj(Mcoef(P),n))(points(n,le)) for le in seen)
        print(n,len(seen),ok)
    random.seed(1)
    for n,t in((5,60),(6,8)):
        print(n,all(lemma(n,points(n,closure(n,{(random.randrange(n),random.randrange(n)) for _ in range(random.randrange(9))}))) for _ in range(t)))
