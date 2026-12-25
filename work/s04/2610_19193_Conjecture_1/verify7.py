"""Exact verification of the computer part of the proof (see writeup.md).
1. generates the 2074 mosaic types with 7 rectangles; 28 have no two rectangles with equal (l,r) or equal (b,t);
2. for each of the 28: exact equal-area positive solution T in Q(sqrt d), checked in exact arithmetic;
3. checks the bilinear identity; 4. T has a congruent pair, or it is the sqrt(19) tiling, where the integer
points of the rational hull are the (p,q)-family and the defect form is 140|p^2-19q^2|.
5. independent test: all tilings of small grids by <=7 rectangles reduce to a type of the list."""
import sympy as sp, json, sys, itertools
from fractions import Fraction as F
from enum7 import types, ok
class Q:  # a+b sqrt d
    d=1
    def __init__(s,a,b=0): s.a=F(a);s.b=F(b)
    def __sub__(s,o): return Q(s.a-o.a,s.b-o.b)
    def __mul__(s,o): return Q(s.a*o.a+Q.d*s.b*o.b,s.a*o.b+s.b*o.a)
    def __eq__(s,o): return s.a==o.a and s.b==o.b
    def pos(s):
        a,b=s.a,s.b
        if a>=0 and b>=0: return a>0 or b>0
        if a<=0 and b<=0: return False
        return (a*a>Q.d*b*b) if a>0 else (a*a<Q.d*b*b)
def conv(e):
    e=sp.expand(sp.nsimplify(e))
    for d in (5,19):
        c=e.coeff(sp.sqrt(d))
        if c!=0: return d,F(int((e-c*sp.sqrt(d)).p),int((e-c*sp.sqrt(d)).q)),F(int(c.p),int(c.q))
    e=sp.Rational(e); return 1,F(int(e.p),int(e.q)),F(0)
def main():
    certs=[]
    L=types(7); G=[t for t in L if ok(t[0])]; assert len(L)==2074 and len(G)==28
    kinds={}
    for T,nx,ny in G:
        X=[sp.Integer(0),sp.Integer(1)]+list(sp.symbols('x2:%d'%nx)); Y=[sp.Integer(0),sp.Integer(1)]+list(sp.symbols('y2:%d'%ny))
        # bilinear identity with general coordinates
        x=sp.symbols('X0:%d'%nx); y=sp.symbols('Y0:%d'%ny)
        assert sp.expand(sum((x[r]-x[l])*(y[t]-y[b]) for l,r,b,t in T)-(x[1]-x[0])*(y[1]-y[0]))==0
        assert nx+ny-4==6
        found=[]
        for s in sp.solve([sp.expand(7*(X[r]-X[l])*(Y[t]-Y[b])-1) for l,r,b,t in T],X[2:]+Y[2:],dict=True):
            cx=[conv(sp.sympify(e).subs(s)) for e in X]; cy=[conv(sp.sympify(e).subs(s)) for e in Y]
            d=max(c[0] for c in cx+cy); Q.d=d
            xs=[Q(c[1],c[2]) for c in cx]; ys=[Q(c[1],c[2]) for c in cy]
            wh=[(xs[r]-xs[l],ys[t]-ys[b]) for l,r,b,t in T]
            if all(w.pos() and h.pos() for w,h in wh):
                assert all(w*h==Q(F(1,7)) for w,h in wh); found.append((d,xs,ys,wh))
        assert len(found)==1
        d,xs,ys,wh=found[0]
        cong=[(i,j) for i in range(7) for j in range(i) if wh[i]==wh[j] or (wh[i][0]==wh[j][1] and wh[i][1]==wh[j][0])]
        un=[(i,j) for i in range(7) for j in range(i) if wh[i]==wh[j]]
        if cong: assert un
        else:
            assert d==19
            # hull: coordinate = a n + b m, (m ~ sqrt19 n). integral points for n=105q, m=105p, p=q mod 2 and only those
            A=[(c.a,c.b) for c in xs+ys]
            M=630
            for (a,b) in A: assert (a*M).denominator==1 and (b*M).denominator==1
            n,m=sp.symbols('n m')
            gens=sp.Matrix([[sp.Rational(a.numerator,a.denominator),sp.Rational(b.numerator,b.denominator)] for a,b in A])
            # the coordinate matrix restricted to basis (p,q)=(1,1),(0,2) must be integral with gcd of 2x2 minors 1
            B=gens*sp.Matrix([[105,0],[105,210]])
            assert all(e.is_integer for e in B)
            g=0
            for i,j in itertools.combinations(range(B.rows),2): g=sp.igcd(g,B[i,0]*B[j,1]-B[i,1]*B[j,0])
            assert g==1
            # areas in V: w*h with w=a n+b m : n^2/7 + coef*(m^2-19 n^2); m^2-19n^2=105^2 E
            co=[w.b*h.b*105**2 for w,h in wh]
            for w,h in wh: assert w.a*h.b+w.b*h.a==0 and w.a*h.a+19*w.b*h.b==F(1,7)
            assert max(co)-min(co)==140
        kinds[(d,bool(cong))]=kinds.get((d,bool(cong)),0)+1
        certs.append((T,nx,ny,d,[(str(c.a),str(c.b)) for c in xs],[(str(c.a),str(c.b)) for c in ys],un))
    print(kinds)
    json.dump(certs,open('certs.json','w'))
    # 5. brute-force test of type completeness
    def tilings(a,b,k):
        full=(1<<(a*b))-1
        def rec(m,k):
            if m==full:
                if k==0: yield []
                return
            if k==0: return
            c=0
            while m>>c&1: c+=1
            x,y=c%a,c//a
            for r in range(x+1,a+1):
                if m>>(y*a+r-1)&1: break
                mm=m
                for t in range(y+1,b+1):
                    row=sum(1<<((t-1)*a+i) for i in range(x,r))
                    if mm&row: break
                    mm|=row
                    for R in rec(mm,k-1): yield [(x,r,y,t)]+R
        yield from rec(0,k)
    def realize(T,a,b):
        """returns type index-path: list of rects as index tuples, x, y"""
        if len(T)==1: return [(0,1,0,1)],[0,a],[0,b],T
        R0=[R for R in T if R[1]==a and R[3]==b][0]; p,_,q,_=R0
        if q>0 and all(R[0]>=p for R in T if R[3]==q and R[1]>p):
            T2=[(l,r,bb,b) if t==q and l>=p else (l,r,bb,t) for (l,r,bb,t) in T if (l,r,bb,t)!=R0]
            I,x,y,O=realize(T2,a,b); s=len(y); y=y+[q]
            J=[(i[0],i[1],i[2],s) if i[3]==1 and x[i[0]]>=p else i for i in I]
            l=[i[0] for i in I if i[3]==1 and x[i[0]]==p]; assert len(l)==1
            return J+[(l[0],1,s,1)],x,y,None
        assert p>0 and all(R[2]>=q for R in T if R[1]==p and R[3]>q)
        T2=[(l,a,bb,t) if r==p and bb>=q else (l,r,bb,t) for (l,r,bb,t) in T if (l,r,bb,t)!=R0]
        I,x,y,O=realize(T2,a,b); s=len(x); x=x+[p]
        J=[(i[0],s,i[2],i[3]) if i[1]==1 and y[i[2]]>=q else i for i in I]
        l=[i[2] for i in I if i[1]==1 and y[i[2]]==q]; assert len(l)==1
        return J+[(s,1,l[0],1)],x,y,None
    for k,a,b in ((5,4,4),(6,4,4),(7,4,4),(7,5,4),(7,5,5)):
        S={tuple(sorted(t[0])) for t in types(k)}; c=0; used=set()
        for T in tilings(a,b,k):
            I,x,y,_=realize(T,a,b); c+=1; key=tuple(sorted(I))
            assert key in S and sorted((x[l],x[r],y[bb],y[t]) for l,r,bb,t in I)==sorted(T); used.add(key)
        print(k,a,b,"tilings",c,"all realize a listed type; types used",len(used),"of",len(S),flush=True)
if __name__=="__main__": main()
