# symbolic skyline search. symbols: 0 -> 0, 1 -> n, >=2 fresh. rect=(x0,y0,x1,y1)
import sys
sys.setrecursionlimit(10000)
USEF=int(sys.argv[1]); NMAX=int(sys.argv[2]) if len(sys.argv)>2 else 7
from collections import Counter
C=Counter(); bad=[]; blan=[]; maxd=[0]
def full(P):
    for a in P:
        for b in P:
            if a[2]==b[0] and a[1]==b[1] and a[3]==b[3]: return True
            if a[3]==b[1] and a[0]==b[0] and a[2]==b[2]: return True
    return False
def pin(P):
    # bottom B=[0,x2]x[0,y1], right Rr=[x2,W]x[0,y2], top=[x1,W]x[y2,H], left=[0,x1]x[y1,H]; and mirror
    for A in P:
        for B in P:
            if A[2]==B[0] and A[1]==B[1]:
                for c in P:
                    if c[2]==B[2] and c[1]==B[3]:
                        for d in P:
                            if d[0]==A[0] and d[1]==A[3] and d[2]==c[0] and d[3]==c[3]: return True
            # mirror: bottom A=[x1,W]x[0,y1], left B=[0,x1]x[0,y2], top=[0,x2]x[y2,H], right=[x2,W]x[y1,H]
            if A[0]==B[2] and A[1]==B[1]:
                for c in P:
                    if c[0]==B[0] and c[1]==B[3]:
                        for d in P:
                            if d[2]==A[2] and d[1]==A[3] and d[0]==c[2] and d[3]==c[3]: return True
    return False
def lt(F,a,b):
    if not USEF: return False
    seen={a};st=[a]
    while st:
        u=st.pop()
        for (p,q) in F:
            if p==u and q not in seen:
                if q==b: return True
                seen.add(q);st.append(q)
    return False
def sub(a,b,st):
    f=lambda z:b if z==a else z
    P,L,c,R,F=st
    return ([tuple(map(f,r)) for r in P],[(s,f(y)) for s,y in L],(c[0],c[1],f(c[2])),[(s,f(y)) for s,y in R],[(f(p),f(q)) for p,q in F])
def settle(r,k,st,d):
    C['settle']+=1; maxd[0]=max(maxd[0],d)
    P,L,c,R,F=st
    if full(P): C['full']+=1; return
    if L:
        s,y=L[0]
        if lt(F,c[2],y): pass
        elif lt(F,y,c[2]): return settle(r,k,(P,L[1:],(s,c[0],y),[(c[1],c[2])]+R,F),d+1)
        else:
            # equal
            P1,L1,c1,R1,F1=sub(c[2],y,st); settle(r,k,(P1,L1[1:],(s,c1[1],y),R1,F1),d+1)
            settle(r,k,(P,L[1:],(s,c[0],y),[(c[1],c[2])]+R,[(y,c[2])]+F),d+1)
            st=(P,L,c,R,[(c[2],y)]+F); F=st[4]
    if R:
        s,y=R[0]
        if lt(F,c[2],y): pass
        elif lt(F,y,c[2]): return settle(r,k,(P,[(c[0],c[2])]+L,(c[1],s,y),R[1:],F),d+1)
        else:
            P1,L1,c1,R1,F1=sub(c[2],y,st); settle(r,k,(P1,L1,(c1[0],s,y),R1[1:],F1),d+1)
            settle(r,k,(P,[(c[0],c[2])]+L,(c[1],s,y),R[1:],[(y,c[2])]+F),d+1)
            st=(P,L,c,R,[(c[2],y)]+F); F=st[4]
    if not L and not R:
        P1=sub(c[2],1,st)[0]
        C['leaf%d'%len(P1)]+=1
        if len(P1)==1 or full(P1): pass
        elif pin(P1): C['pin']+=1
        else: blan.append(P1)
    place(r,k,st,d+1)
def place(r,k,st,d):
    C['place']+=1; maxd[0]=max(maxd[0],d)
    if r==0: C['out']+=1; return
    P,L,c,R,F=st
    if len(L)+0>1000: return
    xl,xr,y=c
    settle(r-1,k+1,([(xl,y,xr,k)]+P,L,(xl,xr,k),R,[(y,k)]+F),d+1)
    place(r-1,k+2,([(xl,y,k+1,k)]+P,[(xl,k)]+L,(k+1,xr,y),R,[(y,k)]+F),d+1)
place(NMAX,2,([],[],(0,1,0),[],[]),0)
print(C,'depth',maxd,'nonpin leaves',len(blan))
def norm(P):
    ids={};o=[]
    for r in sorted(P): o.append(r)
    return o
for b in blan[:40]: print(b[::-1])
