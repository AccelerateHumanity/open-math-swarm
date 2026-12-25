# Minimal n with F_{<=k} M_Z contained in L_n = sum_{|lambda|<=n} Z g(lambda) = sum_{|mu|<=n} Z A_mu.
# Same method as lattice.py, but each L_n is handled in coordinates w.r.t. a Q-basis B_n of
# generators, scaled by the common denominator D_n, so that L_n contains D_n Z^r and HNF mod D_n applies.
import sys, time, cypari2
pari = cypari2.Pari(); pari.allocatemem(2_800_000_000); pari.default('nbthreads', 1)
KMIN, KMAX, NMAX, N = map(int, sys.argv[1:5])
def dimF(w): return sum(1 for a in range(w+1) for b in range(w+1) for c in range(w+1) if 2*a+4*b+6*c <= w)
pari(f"N={N}"); pari(f"NM={NMAX}")
pari("E2=1-24*sum(n=1,N,sigma(n)*q^n)+O(q^(N+1))")
pari("E4=1+240*sum(n=1,N,sigma(n,3)*q^n)+O(q^(N+1))")
pari("E6=1-504*sum(n=1,N,sigma(n,5)*q^n)+O(q^(N+1))")
pari("P=vector(NM+1,r,if(r==1,1+O(q^(N+1)),O(q^(N+1))))")
pari("for(n=1,N, x=q^n/(1-q^n)^2+O(q^(N+1)); forstep(r=NM,1,-1, P[r+1]+=x*P[r]))")
pari("A=vector(NM,r,P[r+1])")
pari("vec(f)=vector(N+1,i,polcoeff(f,i-1,q))~")
pari("gens=List([vec(1+O(q^(N+1)))])")
S = {}
for k in range(KMIN, KMAX+1, 2):
    pari(f"MkL=List(); for(a=0,{k},for(b=0,{k},for(c=0,{k},if(2*a+4*b+6*c<={k},listput(MkL,vec(E2^a*E4^b*E6^c)))))); S{k}=matrixqz(Mat(Vec(MkL)),-2)")
    assert int(pari(f"#S{k}")) == dimF(k)
pending = list(range(KMIN, KMAX+1, 2)); res = {}
t0 = time.time()
for n in range(1, NMAX+1):
    pari(f"forpart(m={n}, my(f=1+O(q^(N+1))); for(i=1,#m,f*=A[m[i]]); listput(gens,vec(f)))")
    if not any(k//2 <= n for k in pending): continue
    pari("G=Mat(Vec(gens)); RC=matindexrank(G); R=Vec(RC[1]); CB=Vec(RC[2]); GR=matrix(#R,#G,i,j,G[R[i],j]); BR=matrix(#R,#CB,i,j,GR[i,CB[j]])")
    r = int(pari("#R")); assert r == dimF(2*n), (n, r)
    pari("X=matsolve(BR,GR); D=denominator(X); H=mathnfmodid(D*X,D)")
    print(f"n={n}: gens={int(pari('#G'))} rank={r} D={pari('factor(D)')} t={time.time()-t0:.0f}", flush=True)
    for k in list(pending):
        if k//2 > n: continue
        pari(f"Z=matsolve(BR, matrix(#R,#S{k},i,j,S{k}[R[i],j])); if(matrix(#G~,#CB,i,j,G[i,CB[j]])*Z!=S{k}, error(\"span\")); W=D*Z")
        ok = int(pari("denominator(W)==1 && denominator(matsolve(H,W))==1"))
        if ok:
            res[k] = n; pending.remove(k)
            print(f"  k={k}: minimal n = {n}; formula floor(k/2)+floor(k/6) = {k//2+k//6}", flush=True)
print("results", res, "unresolved", pending)
