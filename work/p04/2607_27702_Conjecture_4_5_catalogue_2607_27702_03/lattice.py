# Test Conjecture 4.5 of arXiv:2607.27702 for weights k <= KMAX.
# L_n = Z-span of g(lambda), |lambda| <= n, equals Z-span of A_mu = prod A_{mu_i}, |mu| <= n,
# since {s_lambda} and {e_mu} are both Z-bases of Lambda_Z in each degree.
# F_{<=k}M_Z truncated = saturation in Z^{N+1} of span of E2^a E4^b E6^c (integer series), valid
# once it is shown to lie inside some L_n (then each element is a genuine integral quasimodular form).
import sys, time
import cypari2
pari = cypari2.Pari()
pari.allocatemem(2*10**9)
pari.default('nbthreads',1)
KMAX = int(sys.argv[1]); NMAX = int(sys.argv[2]); N = int(sys.argv[3])
def dimF(w):  # dim F_{<= w} M, w even
    return sum(1 for a in range(w+1) for b in range(w+1) for c in range(w+1) if 2*a+4*b+6*c <= w)
code = f"""
N={N}; NM={NMAX};
E2=1-24*sum(n=1,N,sigma(n)*q^n)+O(q^(N+1));
E4=1+240*sum(n=1,N,sigma(n,3)*q^n)+O(q^(N+1));
E6=1-504*sum(n=1,N,sigma(n,5)*q^n)+O(q^(N+1));
P=vector(NM+1,r,if(r==1,1+O(q^(N+1)),O(q^(N+1))));
for(n=1,N, x=q^n/(1-q^n)^2+O(q^(N+1)); forstep(r=min(NM,N),1,-1, P[r+1]+=x*P[r]));
A=vector(NM,r,P[r+1]);
vec(f)=vector(N+1,i,polcoeff(f,i-1,q));
"""
pari(code)
pari("Avec(n)=my(L=List()); forpart(m=n, my(f=1+O(q^(N+1))); for(i=1,#m,f*=A[m[i]]); listput(L,vec(f))); L")
# build L_n columns incrementally
pari("Lcols=List([vec(1+O(q^(N+1)))]);")
H = {}
t0=time.time()
for n in range(1, NMAX+1):
    pari(f"my(L=Avec({n})); for(i=1,#L,listput(Lcols,L[i]))")
    pari(f"H{n}=mathnf(matrix(N+1,#Lcols,i,j,Lcols[j][i])); R{n}=Vec(matindexrank(H{n})[1]); Hs{n}=matrix(#R{n},#H{n},i,j,H{n}[R{n}[i],j])")
    r = int(pari(f"#H{n}"))
    print(f"n={n}: #gens={int(pari('#Lcols'))} rank={r} dimF<=2n={dimF(2*n)} t={time.time()-t0:.1f}", flush=True)
    assert r == dimF(2*n), "truncation not injective / rank deficit"
for k in range(2, KMAX+1, 2):
    pari(f"MkL=List(); for(a=0,{k},for(b=0,{k},for(c=0,{k},if(2*a+4*b+6*c<={k},listput(MkL,vec(E2^a*E4^b*E6^c)))))); Mk=matrix(N+1,#MkL,i,j,MkL[j][i])")
    pari("Sk=matrixqz(Mk,-2)")
    rk = int(pari("#Sk"))
    assert rk == dimF(k)
    found=None; idx=[]
    for n in range(k//2, NMAX+1):  # n < k/2 impossible: rank of L_n < dim F_k
        # index of (Sk + L_n) over L_n restricted: check each column of Sk lies in L_n
        ok = bool(int(pari(f"my(X=matsolve(Hs{n},matrix(#R{n},#Sk,i,j,Sk[R{n}[i],j]))); if(H{n}*X!=Sk, error(\"not in span\")); denominator(X)==1")))
        if ok: found=n; break
    # index of S_k cap L_{n} in S_k for n=k/2
    n0=k//2
    ind = pari(f"denominator(matsolve(Hs{n0},matrix(#R{n0},#Sk,i,j,Sk[R{n0}[i],j])))") if n0>=1 else pari(1)
    ind2 = pari(f"my(H=H{n0}, C=matsolve(Hs{n0},matrix(#R{n0},#Sk,i,j,Sk[R{n0}[i],j])), d=denominator(C), r=#H); matdet(mathnf(matconcat([d*matid(r), d*C])))/d^r") if n0>=1 else pari(1)
    B = k//2 + k//6
    print(f"k={k}: minimal n = {found}, formula floor(k/2)+floor(k/6) = {B}, denom at n=k/2: {ind}, index [F_k M_Z : F_k M_Z cap L_(k/2)] = {1/ind2}", flush=True)
