from certify import add_terms   # check F_K against brute force
from brute import table
N=40; b=table(N)
P=[1]+[0]*N
for p in range(1,N+1,2):
    for n in range(p,N+1): P[n]+=P[n-p]
for K in range(1,31):
    T={}; add_terms(K,1,T); f=[0]*(N+1)
    for s,d in T.items():
        for e,v in d.items():
            for m in range(e,N+1,2*s): f[m]+=v
    for n in range(N+1): assert sum(f[i]*P[n-i] for i in range(n+1))==b[n][K]
print("generating function = brute force for K<=30, n<=40")
def diffs(k, N, one=False):       # exact b_k(n)[, b_{k+1}(n)] for n<=N from the generating function
    out=[]
    for K in (k,k+1):
        T={}; add_terms(K,1,T); f=[0]*(N+1)
        for s,d in T.items():
            for e,v in d.items():
                for m in range(e,N+1,2*s): f[m]+=v
        for p in range(1,N+1,2):
            for n in range(p,N+1): f[n]+=f[n-p]
        out.append(f)
    return out
for k in range(8,22,2):
    x,y=diffs(k,1500); print(k,[n for n in range(1501) if x[n]<y[n]],"(n<=1500)")
for s in (3,5,7,9):
    print("s =",s,[(k,)+tuple(z[k+s] for z in diffs(k,k+s)) for k in range(8,50,4)])
