"""Independent check of the spike counterexample to arXiv:2610.00549, Conjecture 7.1.
Binary vectors: x_i = d_i, y_i = d_i + t for i in P+Q, |P|=|Q|=m; e = sum_P d_i, f = sum_Q d_i.
(a) brute force by GF(2) rank only (e in cl(A) iff rank(A+e)=rank(A)), m = 1,2,3;
(b) transfer count over legs for any m; (c) closed form; all in exact integers."""
from collections import Counter
def rank(vs):
    b=[]
    for v in vs:
        for w in b: v=min(v,v^w)
        if v: b.append(v)
    return len(b)
def brute(m):
    n=2*m; t=1<<n; E=[1<<i for i in range(n)]+[1<<i|t for i in range(n)]
    e=(1<<m)-1; f=e<<m; c=Counter()
    for S in range(1<<2*n):
        A=[E[j] for j in range(2*n) if S>>j&1]
        if rank(A)==len(A): c[rank(A+[e])==len(A),rank(A+[f])==len(A)]+=1
    return c
def transfer(m):
    st=Counter({(0,1,0,1,0):1})   # full legs, P all hit, parity of y on P, Q all hit, parity on Q
    for leg in range(2*m):
        new=Counter()
        for (b,p,a,q,c),n in st.items():
            for x in (0,1):
                for y in (0,1):
                    B=b+x*y
                    if B>1: continue          # two full legs form a circuit
                    s=(B,p&(x|y),a^y,q,c) if leg<m else (B,p,a,q&(x|y),c^y)
                    new[s]+=n
        st=new
    c=Counter()
    for (b,p,a,q,d),n in st.items(): c[bool(p and (b or not a)),bool(q and (b or not d))]+=n
    return c
def gamma(c): return c[1,1]*c[0,0]-c[1,0]*c[0,1]
for m in (1,2,3):
    assert +brute(m)==+transfer(m); print("brute = transfer, m =",m)
for m in range(1,16):
    c=transfer(m); Z=sum(c.values()); G=gamma(c)
    # Gamma = 6^(2m) * m(12-m)/36
    assert 36*G==6**(2*m)*m*(12-m)
    print(m,"Z =",Z,"I11,I10,I01,I00 =",c[1,1],c[1,0],c[0,1],c[0,0],"Gamma =",G,"cov = %.3e"%(G/Z**2))
