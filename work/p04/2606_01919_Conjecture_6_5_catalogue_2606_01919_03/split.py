# Exact test of the per-l splitting scheme:
#  T_l := wlo*O_{2l-1} + whi*O_{2l+1} - (B_l - A_{2l}) >=_q 0, with
#  wlo = 1 (l=1), 1/2 (l>=2);  whi = 1 (l=L=floor(k/4)), 1/2 (l<L)  [O_m := 0 if 2m>k]
# If all T_l >= 0 then H_k = sum_l T_l + (unused nonnegative odd terms) >= 0.
# Reports for each k the max over l,d of (B_l-A_{2l})_d / (wlo O_lo + whi O_hi)_d.
import sys
from fractions import Fraction
K0,K=int(sys.argv[1]),int(sys.argv[2])
row=[[1]]
for n in range(1,K+1):
    new=[]
    for j in range(n+1):
        c=[0]*(j*(n-j)+1)
        if j>=1:
            for i,x in enumerate(row[j-1]): c[i]+=x
        if j<=n-1:
            for i,x in enumerate(row[j]): c[i+j]+=x
        new.append(c)
    row=new
    k=n
    if k<K0: continue
    L=k//4
    def O(m,d):
        if m<1 or 2*m>k: return 0
        i=d-2*m*(m+1); p=row[2*m]
        return p[i] if 0<=i<len(p) else 0
    worst=(0,None); w2=(0,None); fail=[]
    for l in range(1,L+1):
        p=row[4*l]; s=8*l*l+3*l
        for i in range(len(p)):
            d=s+i
            b=p[i]; a=p[i-l] if i-l>=0 else 0
            ex=b-a
            if ex<=0: continue
            wl=Fraction(1) if l==1 else Fraction(1,2)
            wh=Fraction(1) if l==L else Fraction(1,2)
            den=wl*O(2*l-1,d)+wh*O(2*l+1,d)
            if den<ex: fail.append((l,d,ex,float(den)))
            r=Fraction(ex)/den if den else None
            if r is not None and r>worst[0]: worst=(r,(l,d))
            if r is not None and 2<=l<L and r>w2[0]: w2=(r,(l,d))
    print(k,"max ratio %.4f at (l,d)=%s"%(float(worst[0]),worst[1]),"| l in [2,L-1]: %.4f at %s"%(float(w2[0]),w2[1]),"FAIL" if fail else "ok",fail[:3],flush=True)
