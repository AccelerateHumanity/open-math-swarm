"""Compare the right side of Conj 7.8 with the paper's Appendix B table (rank 4, 5), symbolically."""
import sympy as sp
x=sp.symbols('x0:9');y=sp.symbols('y0:9')
rk=lambda w:sum(map(int,w))
def s(w):
    if w=='':return sp.Integer(1)
    k=len(w)-len(w.lstrip('1'))
    if k==len(w): return sp.expand(sp.Matrix(k,k,lambda i,j:x[i+1] if i==j else y[i+1] if j==i+1 else 1 if i==j+1 else 0).det())
    v=w[k+1:];r=rk(v)
    return sp.expand(sp.Matrix(k+1,k+1,lambda i,j:(y[1+r] if i==0 else x[i+2+r]) if i==j else (x[1+r]*y[2+r] if i==0 else y[i+2+r]) if j==i+1 else 1 if i==j+1 else 0).det()*s(v))
def down(w):
    k=len(w)-len(w.lstrip('2'));r=[(w[:k]+w[k+1:],w[k+1:])] if k<len(w) else []
    return r+[('2'*j+'1'+w[j+1:],w[j+1:]) for j in range(k)]
def dim(w): return 1 if w=='' else sum(dim(v) for v,_ in down(w))
def R(w):
    r=sp.Integer(1)
    if w:
        for v,u in down(w): r*=R(v)*(s(v)/s(u))**dim(v)
    return sp.factor(r)
_,x1,x2,x3,x4=x[:5];_,y1,y2,y3=y[:4]
s1=x1*x2-y1; s3=x1*x2*x3-x3*y1-x1*y2; b=x3*y1-x1*y2
T={'21':y1*s1,'121':y1*s1,'211':y1*y2**2*(x1*x2*x3-x3*y1+x1*y2),'22':y2**2*x1**3*s1*b,'1121':y1*s1,'1211':y1*y2**2*s3,'122':y2**2*x1**3*s1*b,
'2111':y1*y2**2*y3**3*(x1*x2*x3*x4-x3*x4*y1-x1*x4*y2-x1*x2*y3+y1*y3),'212':y2**2*y3**3*x1**4*s1*(x3*x4*y1-x1*x4*y2-y1*y3),
'221':y1**5*y2**2*y3**6*b*(x4*y2-x2*y3)**2*s1**5*s3}
for w,t in T.items():
    r=R(w); print(w,sp.simplify(r-t)==0,'' if sp.simplify(r-t)==0 else r)
