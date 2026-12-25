# checks for Section 5-6 of writeup.md: every edge (x,s x) that is needed is of one of the treated kinds, and the unique-common-cover claims
import sys
from common import *
def up1(a,r): return length(act(a,r))==length(a)+1
def common_up(a,b,n):
    A={act(a,r) for r in refl(n) if up1(a,r)}; return A&{act(b,r) for r in refl(n) if up1(b,r)}
def common_dn(a,b,n):
    f=lambda a:{act(a,r) for r in refl(n) if length(act(a,r))==length(a)-1}
    return f(a)&f(b)
from collections import Counter
for n in range(4,int(sys.argv[1])+1):
    cnt=Counter()
    for m in range(n):
        k=n-m; Q=quotient(n,m); id_=std((0,)*m+(1,)*k,m)
        for c in Q:
            q=std(c,m); des=[i for i in range(n) if length(act(q,simple(n,i)))<length(q)]
            if len(des)!=1 or c[-1]==1: continue
            x=act(q,simple(n,des[0])); cx=cls(x,m)
            assert std(cx,m)==x
            for s in range(n):
                if s==m: continue
                sx=left(x,s); assert length(sx)==length(x)+1
                r=[r for r in refl(n) if act(x,r)==sx]; assert len(r)==1; r=r[0]
                if r[0]=='s' and r[1]==0 or r[0]=='+' and r[2]==r[1]+1: cnt['weak']+=1; continue
                if r[2]<n-1:
                    assert abs(x[-1])<n or m<n-1; cnt['inner']+=1; continue
                if r[0]=='+':
                    p=r[1]; a,b=x[p],x[-1]; D=x[p+1:-1]
                    ca,cb=cls((a,b),m); assert ca==cb and D and all(e!=ca for e in cls(D,m))
                    for d in D:
                        spare=[z for z in x if z not in (a,b,d) and (abs(z)<n or m<n-1)]; assert spare
                    cnt['swap']+=1
                elif r[0]=='s': assert m==1 and x[-1]==1 and s==0; cnt['S1']+=1
                else:
                    assert m==n-2 and x==tuple(range(1,n-1))+(-(n-1),n) and sx==tuple(range(1,n-1))+(-n,n-1); cnt['S2']+=1
    # S1 rhombi
    for z in group(n):
        if z[-1]!=1: continue
        v=z[-2]
        if abs(v)<3: continue
        w=z[:-2]
        if v>0:
            assert common_up(w+(-1,v),w+(v,1),n)=={w+(v,-1)}
        else:
            assert common_dn(w+(1,v),w+(v,-1),n)=={w+(v,1)}
        assert length(z[:-1]+(-1,))==length(z)+1
    # S2 rhombi
    for w in group(n-2):
        if w[-1]!=-1: continue
        w=w[:-1]
        A=w+(-(n-1),-1,n);B=w+(-(n-1),n,-1);C=w+(-n,-1,n-1);D=w+(-n,n-1,-1);A1=w+(-1,-(n-1),n);C1=w+(-1,-n,n-1)
        assert length(D)==length(B)+1==length(C)+1
        assert common_dn(B,C,n)=={A} and common_up(C,A1,n)=={C1}
    # disjoint supports (Lemma 3), not both sign changes
    if n==4:
        for v in group(n):
            for r in refl(n):
                for i in range(n):
                    t=simple(n,i)
                    if {r[1],r[2]}&{t[1],t[2]} or (r[0]=='s' and t[0]=='s'): continue
                    if up1(v,r) and up1(v,t): assert common_up(act(v,r),act(v,t),n)=={act(act(v,r),t)}
                    if up1(act(v,r),r) or up1(act(v,t),t):
                        if length(act(v,r))==length(v)-1 and length(act(v,t))==length(v)-1: assert common_dn(act(v,r),act(v,t),n)=={act(act(v,r),t)}
    print(n,dict(cnt),flush=True)
