# Independent check: literal Lean definitions vs the counterexample, written from the statement only.
from itertools import product
from fractions import Fraction as Fr
def N(w,m):
    # occurrences of the factor 0^(2m) c, c != 0, counted literally
    k=2*m; return sum(1 for i in range(len(w)-k) if not any(w[i:i+k]) and w[i+k]!=0)
def inS(w,m): return N(w,m)%2==1 and not(len(w)>=m and (not any(w[:m]) or not any(w[-m:])))
for q,m,L in((2,1,14),(2,2,15),(3,1,9)):
    S={w for n in range(L+1) for w in product(range(q),repeat=n) if inS(w,m)}
    bad=sum(1 for w in S for i in range(len(w)+1) if w[:i] in S and w[i:] in S)
    print("q,m,L",q,m,L,"|S|",len(S),"violations x*y in S:",bad,"empty word in S:",() in S)
# exact layer densities by DP: state=(initial phase, current run, parity N, parity Gamma)
def dens(q,m,g,n0,nmax):
    # g: 0 none; else (a in Gamma?, number of other letters in Gamma)
    ina,oth=g; k=2*m
    st={(0,0,0,0,0):1.0} # (started?, lead run capped m, run capped 2m, N par, G par)
    out={}
    for n in range(1,nmax+1):
        t={}
        for (s,l,r,p,h),v in st.items():
            key=(s,l if s else min(l+1,m),min(r+1,k),p,h^ina); t[key]=t.get(key,0)+v/q
            pp=p^(r>=k)
            for c,cnt in((1,oth),(0,q-1-oth)):
                if cnt: key=(1,l,0,pp,h^c); t[key]=t.get(key,0)+v*cnt/q
        st=t
        out[n]=(sum(v for (s,l,r,p,h),v in st.items() if p and l<m and r<m),
                sum(v for (s,l,r,p,h),v in st.items() if p and l<m and r<m and not h))
    return out
# DP against brute force
for q,m,G in((2,1,{0}),(2,1,{1}),(3,1,{0,2})):
    d=dens(q,m,(int(0 in G),len(G-{0})),0,8)
    for n in range(1,9):
        W=[w for w in product(range(q),repeat=n) if inS(w,m)]
        assert abs(d[n][0]-len(W)/q**n)<1e-12 and abs(d[n][1]-sum(1 for w in W if sum(x in G for x in w)%2==0)/q**n)<1e-12
print("DP = brute force")
for q,m,T in((2,3,8000),(2,4,40000),(3,2,8000),(3,3,40000)):
    for ina in(0,1):
        for oth in range(q):
            if ina+oth==0: continue
            d=dens(q,m,(ina,oth),0,T); I=range(T-200,T)
            print("q",q,"m",m,"Gamma",(ina,oth),"interval averages S, S\\O: %.4f %.4f"%tuple(sum(d[n][j] for n in I)/200 for j in(0,1)),"lower bounds %.4f %.4f"%(.5-2*q**-m,.25-2*q**-m))
