# Generating function, own implementation without Gaussian-binomial/closed form for the first product:
# cell: arm a, leg l, column j, row length m=j+a odd. rows above: odd parts >=m; l rows below: odd parts in [j,m];
# other rows: odd parts <j. Exact Python integers, all n<=N.
import sys
N=700
def geo(A,s):
    for n in range(s,len(A)): A[n]+=A[n-s]
def coef(K):
    # common factor 1/prod(odd) taken out: F_K = sum q^m * h_l(q^r..q^m) * prod_{odd r<=i<m}(1-q^i)
    F=[0]*(N+1)
    for a in range(K):
        l=K-1-a
        for j in range(1,N+1):
            m=j+a
            if m%2==0: continue
            r=j if j%2 else j+1
            if m+l*r>N: break
            # h_l(q^r,...,q^m), truncated, via dict DP on shifted exponents
            L=N-m-l*r
            h=box(l,(m-r)//2,L//2)
            A=[0]*(L+1)
            for e,v in enumerate(h): A[2*e]=v
            for i in range(r,m,2):
                if i>L: break
                for n in range(L,i-1,-1): A[n]-=A[n-i]
            o=m+l*r
            for n in range(L+1): F[o+n]+=A[n]
    for i in range(1,N+1,2): geo(F,i)
    return F
C={}
def box(l,w,L):  # partitions of e with at most l parts, each <=w, e<=L
    key=(l,w)
    if key not in C or len(C[key])<L+1:
        M=N//2
        # G(l,w)=G(l-1,w)+q^l G(l,w-1): l parts allowed, remove first column if exactly l parts
        if l==0 or w==0: C[key]=[1]+[0]*M
        else:
            x=box(l-1,w,M); y=box(l,w-1,M)
            C[key]=[x[e]+(y[e-l] if e>=l else 0) for e in range(M+1)]
    return C[key][:L+1]
prev=None
b={}
for K in range(3,24): b[K]=coef(K)
print(b[3][82],b[4][82],b[10][13],b[11][13])
for k in range(4,23,2): print(k,[n for n in range(N+1) if b[k][n]<b[k+1][n]],flush=True)
