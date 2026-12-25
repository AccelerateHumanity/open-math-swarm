"""Independent check: tensor written from the Lean definition of `choi`, paper's definitions (Sec. 2, 3.1)."""
import itertools, sympy as sp, numpy as np
R=range(3); T=list(itertools.product(R,repeat=4)); H=sp.Rational(1,2)
def choi(i,j,k,l):
    if i==k and j==l: return sp.Integer(1 if i==j else 2 if j==(i+1)%3 else 0)
    return -H if (i==j and k==l) or (i==l and j==k) else sp.Integer(0)
A={t:choi(*t) for t in T}
I={(i,j,k,l):int(i==k and j==l) for i,j,k,l in T}
B={t:2*I[t]-A[t] for t in T}
assert all(A[i,j,k,l]==A[k,j,i,l]==A[k,l,i,j] for i,j,k,l in T)
assert all(A[t]<=0 for t in T if not I[t]); assert all(v>=0 for v in B.values())
# M-eigenpair (2; e1, e3) of B
x=[1,0,0]; y=[0,0,1]
assert [sum(B[i,j,k,l]*y[j]*x[k]*y[l] for k in R for j in R for l in R) for i in R]==[2*v for v in x]
assert [sum(B[i,j,k,l]*x[i]*x[k]*y[l] for i in R for k in R for l in R) for j in R]==[2*v for v in y]
# numerical lambda_max(B): maximise the form over the two spheres by alternating eigenvectors
b=np.array([float(B[t]) for t in T]).reshape(3,3,3,3); rng=np.random.default_rng(0); best=0
for _ in range(3000):
    v=rng.normal(size=3); v/=np.linalg.norm(v)
    for _ in range(60):
        w,U=np.linalg.eigh(np.einsum('ijkl,j,l->ik',b,v,v)); u=U[:,-1]
        w,U=np.linalg.eigh(np.einsum('ijkl,i,k->jl',b,u,u)); v=U[:,-1]
    best=max(best,w[-1])
print("numerical lambda_max(B) =",best); assert abs(best-2)<1e-9
# not SOS, as a dual certificate: a symmetric functional W on z=x(kron)y, W PSD, compatible with
# x_i y_j x_k y_l = x_k y_j x_i y_l, and <A,W> < 0.
W=sp.zeros(9,9)
for i in R:
    for k in R: W[4*i,4*k]=1
def build(e,d):
    M=W.copy()
    for i in R:
        M[3*i+(i+1)%3,3*i+(i+1)%3]=d; M[3*i+(i+2)%3,3*i+(i+2)%3]=e
        k=(i+1)%3; p,q=3*i+k,3*k+i; M[p,q]=M[q,p]=1
    return M
M=build(4,sp.Rational(1,4))
assert all(M[3*i+j,3*k+l]==M[3*k+j,3*i+l] for i,j,k,l in T)
assert all(v>=0 for v in M.eigenvals())
print("<A,W> =",sum(A[i,j,k,l]*M[3*i+j,3*k+l] for i,j,k,l in T))
assert sum(A[i,j,k,l]*M[3*i+j,3*k+l] for i,j,k,l in T)<0
print("ok")
