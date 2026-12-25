# Conj 1.15 of 2607.03116: expand s_{l v m}s_{l ^ m}-s_l s_m in factorial Schur basis by localization,
# coefficients as polynomials in alpha_i=y_{i+1}-y_i (y_1=0); test nonnegativity.
# args: k, max part of lambda/mu, max part of nu
import sys,itertools,time
from flint import fmpz_mpoly_ctx,Ordering
k,a,b=map(int,sys.argv[1:4]); N=b+k
ctx=fmpz_mpoly_ctx.get(['a%d'%i for i in range(1,N)],Ordering.lex); g=ctx.gens(); zero=ctx.constant(0); one=ctx.constant(1)
y=[zero]
for t in g: y.append(y[-1]+t)          # y[i] is y_{i+1}
def parts(m): return sorted((p for p in itertools.product(range(m,-1,-1),repeat=k) if all(p[i]>=p[i+1] for i in range(k-1))),key=sum)
P=parts(b); Q=parts(a)
def perms():
    for p in itertools.permutations(range(k)):
        s=1
        for i in range(k):
            for j in range(i): s*= -1 if p[j]>p[i] else 1
        yield p,s
PM=list(perms())
fac=[[one] for _ in range(N)]
for r in range(N):
    for p in range(N): fac[r].append(fac[r][-1]*(y[r]-y[p]))
le=lambda u,v: all(x<=z for x,z in zip(u,v))
S={}
for nu in P:
    idx=[nu[j]+k-1-j for j in range(k)]
    V=one
    for i in range(k):
        for j in range(i+1,k): V=V*(y[idx[i]]-y[idx[j]])
    for l in P:
        if le(l,nu):
            d=zero
            for p,s in PM:
                t=one
                for i in range(k): t=t*fac[idx[p[i]]][l[i]+k-1-i]
                d=d+s*t
            q,r=divmod(d,V); assert r==0; S[l,nu]=q
print('table',len(S),flush=True)
t0=time.time();cnt=0;bad=0;ncoef=0
for i,l in enumerate(Q):
    for m in Q[i+1:]:
        if le(l,m) or le(m,l): continue
        J=tuple(map(max,l,m));M=tuple(map(min,l,m)); d={}
        for nu in P:
            if not le(J,nu): continue
            v=S[J,nu]*S[M,nu]-S[l,nu]*S[m,nu]
            for r,c in d.items():
                if le(r,nu): v=v-c*S[r,nu]
            if v==0: continue
            q,r=divmod(v,S[nu,nu]); assert r==0
            d[nu]=q; ncoef+=1
            if any(int(c)<0 for c in q.coeffs()):
                bad+=1
                if bad<=5: print('NEG',l,m,nu,str(q)[:300],flush=True)
        cnt+=1
print('k',k,'a',a,'b',b,'pairs',cnt,'coeffs',ncoef,'bad',bad,'sec',round(time.time()-t0),flush=True)
