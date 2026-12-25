# exact check of a cluster monomial via sympy Ptolemy recursion
import sympy as sp,sys,itertools,ast
def expand(N,T,M):
    xs=sp.symbols('x0:%d'%len(T)); idx={tuple(sorted(e)):i for i,e in enumerate(T)}; memo={}
    def isE(a,b): a,b=sorted((a,b)); return b-a in(1,N-1) or (a,b) in idx
    def cr(a,b,c,d): return len({a,b,c,d})==4 and ((a<c<b)!=(a<d<b))
    def P(a,b):
        a,b=sorted((a,b))
        if (a,b) in memo: return memo[(a,b)]
        if b-a in(1,N-1): r=sp.Integer(1)
        elif (a,b) in idx: r=xs[idx[(a,b)]]
        else:
            c,d=next(e for e in idx if cr(a,b,*e) and isE(a,e[0]) and isE(a,e[1]))
            r=sp.cancel((P(a,c)*P(b,d)+P(a,d)*P(b,c))/xs[idx[(c,d)]])
        memo[(a,b)]=r; return r
    f=sp.Integer(1)
    for (a,b),e in M: f*=P(a,b)**e
    f=sp.cancel(sp.together(f)); num,den=sp.fraction(f)
    num=sp.Poly(sp.expand(num),*xs); dd=sp.Poly(den,*xs)
    assert len(dd.terms())==1; dm,dc=dd.terms()[0]
    return {tuple(a-b for a,b in zip(m,dm)):sp.Integer(c)/dc for m,c in num.terms()},len(T)
def check(C,n):
    bad=[]
    for k,v in C.items():
        for j in range(n):
            k1=list(k);k1[j]+=1;k2=list(k1);k2[j]+=1
            w=C.get(tuple(k2),0)
            if w and C.get(tuple(k1),0)**2<v*w: bad.append((k,j,v,C.get(tuple(k1),0),w))
    return bad
if __name__=="__main__":
    N=int(sys.argv[1]);T=ast.literal_eval(sys.argv[2]);M=ast.literal_eval(sys.argv[3])
    C,n=expand(N,T,M); b=check(C,n); print("terms",len(C),"violations",len(b),b[:3])
