"""Ratio M/P (subtracted/added part of H_k, 2606.01919 eq 30) in degree bands, exact integers, k=40..100."""
import re
src=open('hk.py').read()
ns={}
exec(src[:src.index("r=[np.array")],ns); np=ns['np'];row=ns['row']
r=[np.array([1],dtype=object)]
for k in range(1,101):
    r=row(r,k)
    if k not in (30,45,60,61,62,63,100): continue
    D=max(max(2*l*(l+1)+2*l*(k-2*l) for l in range(1,k//2+1)),max(l*(8*l+3)+4*l*(k-4*l) for l in range(1,k//4+1)))
    P=np.zeros(D+1,dtype=object);M=P.copy()
    for l in range(1,k//2+1): s=2*l*(l+1); P[s:s+len(r[2*l])]+=r[2*l]
    for l in range(1,k//4+1): s=l*(8*l+3); M[s:s+len(r[4*l])]+=r[4*l]
    bands=[(4,60),(60,100),(100,200),(200,D//4),(D//4,D//2),(D//2,3*D//4),(3*D//4,D-60),(D-60,D+1)]
    out=[]
    for a,b in bands:
        z=[(float(M[i])/float(P[i]) if P[i] else (9 if M[i] else 0),i) for i in range(a,b)]
        out.append('%.3f@%d'%max(z) if z else '-')
    print(k,D,out,'neg',sum(1 for i in range(D+1) if P[i]<M[i]),flush=True)
