# Conjecture S (Erdmann-Klasz-Marczinzik) test on G = (C_p)^2 x| C_r, C_r acting on F_{p^2} by an element of order r, K = F_p.
# H^*(C_p^2,F_p) = Lambda(x1,x2) (x) F_p[y1,y2], weights of x_i,y_i: c, c*p (c = -1 generator weight); Ext^n(S,S) = (H^n (x) End S)^{C_r}.
import math
def weights_Hn(n,r,p):
    W=set()
    for e1 in (0,1):
        for e2 in (0,1):
            m=n-e1-e2
            if m<0 or m%2:continue
            m//=2
            for m1 in range(m+1):
                W.add(((e1+m1)+(e2+m-m1)*p)%r)
    return W
for p in [2,3,5,7,11,13]:
    for r in range(2,p*p):
        if (p*p-1)%r or (p-1)%r==0:continue
        # need order of p mod r = 2 (so the action is irreducible over F_p): r does not divide p-1
        for a in range(1,r):
            orb=set();x=a
            while x not in orb:orb.add(x);x=x*p%r
            E={(u-v)%r for u in orb for v in orb}
            if p==2 and False:pass
            if 0 in weights_Hn(1,r,p):continue
            if not (E & {(-w)%r for w in weights_Hn(1,r,p)}):continue
            bad=[n for n in range(1,4*r+3) if not (E & {(-w)%r for w in weights_Hn(n,r,p)})]
            if bad:print("p",p,"r",r,"a",a,"dimS",len(orb),"Ext^n(S,S)=0 for n in",bad[:10])
