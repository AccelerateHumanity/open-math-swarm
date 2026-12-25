# genus-0 test of Tanisali-Wessel Conjecture A over F_p (linear conditions, so valid over closure)
import random, itertools, sys
p=1000003
def rank_basis(rows, ncols):
    rows=[r[:] for r in rows]; basis=[]; piv=[]
    for r in rows:
        for (pc,b) in zip(piv,basis):
            if r[pc]: c=r[pc]; r=[(x-c*y)%p for x,y in zip(r,b)]
        nz=next((i for i,x in enumerate(r) if x),None)
        if nz is None: continue
        inv=pow(r[nz],p-2,p); r=[x*inv%p for x in r]
        for j in range(len(basis)):
            if basis[j][nz]: c=basis[j][nz]; basis[j]=[(x-c*y)%p for x,y in zip(basis[j],r)]
        basis.append(r); piv.append(nz)
    return basis,piv
def nullspace(rows,ncols):
    basis,piv=rank_basis(rows,ncols)
    free=[j for j in range(ncols) if j not in piv]; ns=[]
    for f in free:
        v=[0]*ncols; v[f]=1
        for b,pc in zip(basis,piv): v[pc]=(-b[f])%p
        ns.append(v)
    return ns
from math import comb
def taylor_form(N,P,j):
    # linear form on coeff vector (deg<=N): j-th Taylor coeff at x=P (P='inf' -> coeff of x^(N-j))
    if P=='inf':
        v=[0]*(N+1); v[N-j]=1; return v
    return [comb(i,j)*pow(P,i-j,p)%p if i>=j else 0 for i in range(N+1)]
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y: r[i+j]=(r[i+j]+x*y)%p
    return r
def test(N,forms):
    S=nullspace(forms,N+1); k=len(S)
    prods=[mul(S[i],S[j]) for i in range(k) for j in range(i,k)]
    B2,piv2=rank_basis(prods,2*N+1); d2=len(B2)
    if d2>3*k-4: return None
    m=2*k-2; df=2*N-m
    ann=nullspace(B2,2*N+1)  # annihilator of S^2: vectors lam with lam.v=0 for v in S^2 (S^2 basis rows) -> nullspace of B2 as matrix gives lam
    # conditions on f (coeffs 0..df): for each i<=m, lam . (x^i f) = 0
    rows=[]
    for lam in ann:
        for i in range(m+1):
            rows.append([lam[i+t] for t in range(df+1)])
    sol=nullspace(rows,df+1) if rows else [[1]]
    return k,d2,len(sol)
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
pts=['inf',0,1,2,5]
cnt=0;viol=0;global_beyond=[]
for trial in range(int(sys.argv[2]) if len(sys.argv)>2 else 2000):
    k=random.randint(9,13); b=random.randint((k+3+1)//2, k-3)
    N=k+b-1
    # choose b conditions: holes j at various points, low j more likely
    conds=set()
    while len(conds)<b:
        P=random.choice(pts); j=random.choice([0,1,1,2,2,3,3,4,5,6])
        if P=='inf' and j==0: continue  # keep degree N (D minimal)
        conds.add((P,j))
    forms=[taylor_form(N,P,j) for (P,j) in conds]
    r=test(N,forms)
    if r is None: continue
    k2,d2,ns=r; cnt+=1
    # b actual = N+1-k2
    if 2*(N+1-k2) <= k2+2: continue
    global_beyond.append(1)
    if ns==0:
        viol+=1; print("VIOLATION?",N,sorted(conds,key=str),k2,d2,flush=True)
print("small-square cases:",cnt,"beyond Thm B:",len(global_beyond),"violations",viol)
