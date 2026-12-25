# Independent recheck: tables are parsed from solution.lean itself; no code shared with the author's scripts.
import re,ast,os
from math import gcd
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','solution.lean')).read()
i=src.index('def cert :'); s=src[i:]; s=s[s.index(':= [')+3:]; s=s[:s.index('/--')].strip()
cert=ast.literal_eval(s)
i=src.index('def small :'); s=src[i:]; s=s[:s.index('| _ => []')]
small={int(a):ast.literal_eval(b.strip()) for a,b in re.findall(r'\| (\d+) => (\[.*?\])(?=\s*\||\s*$)',s,re.S)}
print('rows',len(cert),'small',{n:len(v) for n,v in small.items()})
E=[(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)]
known={(1,0),(0,1),(1,-1)}; mx=0; last=None
for r,(v,S,R,T) in enumerate(cert):
    assert len(R)<len(T) and len(set(S+R))==len(S+R) and len(set(S+T))==len(S+T)
    kn=known|{(-a,-b) for a,b in known}
    for X in (S+R,S+T):
        for x in X:
            for y in X:
                if x!=y:
                    for e in E:
                        w=(x[0]-y[0]-e[0],x[1]-y[1]-e[1]); d=abs(v[0]*w[1]-v[1]*w[0])
                        if w in kn: continue
                        assert 0<d<=28,(r,v,w,d); mx=max(mx,d)
    def mult(w):
        if v==(0,0): return w==(0,0)
        return any(w==(k*v[0],k*v[1]) for k in range(-60,61))
    for t in T:
        for e in E:
            assert any(mult((t[0]+e[0]-x[0]-f[0],t[1]+e[1]-x[1]-f[1])) for x in S+R for f in E),(r,t,e)
    assert (v==(0,0))==(r==len(cert)-1); known.add(v)
print('lattice certificate OK; largest determinant needed',mx)
def dif(n,p,q): return {0,p%n,-p%n,q%n,-q%n,(p-q)%n,(q-p)%n}
for n,L in small.items():
    pr=set(); dom=True
    for p,q,X,Y in L:
        D=dif(n,p,q); X=[x*p+y*q for x,y in X]if any(y for _,y in X) else [x for x,_ in X]
        assert all(y==0 for _,y in Y); Y=[x for x,_ in Y]
        for Z in (X,Y): assert all((a-b)%n not in D for i,a in enumerate(Z) for j,b in enumerate(Z) if i!=j)
        assert len(X)<len(Y); dom&=({(x+d)%n for x in X for d in D}==set(range(n)))
        assert p%n and q%n and (p-q)%n; pr.add((p%n,q%n))
    if n in(14,15): print(n,'pairs',len(pr),'needed',sum(gcd(a,n)==1 for a in range(n))*(n-2),'X dominating',dom)
    else:
        assert pr>={(1,t) for t in range(2,n)}; assert dom
print('small tables OK')
