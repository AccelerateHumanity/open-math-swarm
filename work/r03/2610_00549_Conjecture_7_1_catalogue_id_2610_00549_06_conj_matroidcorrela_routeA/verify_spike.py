"""Exact checks. Binary matroid: legs i in P u Q, vectors x_i=(delta_i,0), y_i=(delta_i,1); e=(1_P,0), f=(1_Q,0).
(1) brute force over all subsets (explicit GF(2) spans) against the transfer formula, small p,q, several rational weights
(2) formula at p=q=13, all weights 1; (3) squarefree coefficient of the p=2,q=3 example."""
from fractions import Fraction as Fr
def brute(p,q,wt):
    n=p+q; vs=[]; w=[]
    for i in range(n):
        vs+= [1<<i, 1<<i|1<<n]; w+=[wt[i],wt[i]]
    e=sum(1<<i for i in range(p)); f=sum(1<<i for i in range(p,n)); I=[[Fr(0)]*2 for _ in 'ab']
    def go(i,span,W):
        if i==2*n: I[e in span][f in span]+=W; return
        go(i+1,span,W)
        if vs[i] not in span: go(i+1,span|{x^vs[i] for x in span},W*w[i])
    go(0,frozenset([0]),Fr(1)); return I
def formula(p,q,z,w):
    # returns Z, N_e, N_f, N_ef ; leg of P: miss 1, one element 2z, both z^2
    t,s=2*z,2*w; TP,TQ=(1+t)**p,(1+s)**q
    fP,fQ=p*z*z,q*w*w
    Z=TP*TQ+fP*(1+t)**(p-1)*TQ+TP*fQ*(1+s)**(q-1)
    hP,hQ=t**p,s**q
    Ne=hP/2*TQ+fP*t**(p-1)*TQ+hP*fQ*(1+s)**(q-1)
    Nf=TP*hQ/2+fP*(1+t)**(p-1)*hQ+TP*fQ*s**(q-1)
    Nef=hP*hQ/4+fP*t**(p-1)*hQ+hP*fQ*s**(q-1)
    return Z,Ne,Nf,Nef
for p,q in [(1,1),(1,2),(2,2),(2,3),(3,3)]:
    for z,w in [(Fr(1),Fr(1)),(Fr(2,3),Fr(5,7))]:
        I=brute(p,q,[z]*p+[w]*q); (a,b),(c,d)=I
        assert (a+b+c+d,c+d,b+d,d)==formula(p,q,z,w); print("ok",p,q,z,w)
for p in (11,12,13):
    Z,Ne,Nf,Nef=formula(p,p,Fr(1),Fr(1)); print(p,"Gamma =",Z*Nef-Ne*Nf,"cov =",float((Z*Nef-Ne*Nf)/Z**2), "Z,Ne,Nef",Z,Ne,Nef)
Z,Ne,Nf,Nef=formula(12,12,Fr(7,10),Fr(7,10)); print("p=q=12 z=7/10 Gamma sign",float((Z*Nef-Ne*Nf)/Z**2))
