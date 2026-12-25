# Geometric check of Lemmas 6.2 and 6.3 for 9<=r<=R: positions of w1,w2,w3 (equal degree) from levels and short distances; then w4.
import sys
from collections import defaultdict
R=int(sys.argv[1]); R2=int(sys.argv[2]); rest62=0; rest63=0; bad=0; gap=0
for r in range(9,R+1):
    sh=(r-1)//2; rv=lambda T:tuple(sorted(r+1-x for x in T))
    g=defaultdict(set)
    for x in range(1,r+1):
        for y in range(x+1,r+1):
            for z in range(y+1,r+1):
                T=(x,y,z); lev=tuple(sorted(min(t,r+1-t) for t in T)); ds=tuple(sorted(d for d in(y-x,z-y,z-x) if d<=sh))
                g[lev,ds].add(min(T,rv(T)))
    for (lev,ds),c in g.items():
        if len(c)>1: # must be the ambiguous configuration of Case 3: b=c, 2a+b>=r/2, Type 1 against Type 3
            rest62+=1
            h3,h2,h1=lev; b=h1-h2; cc=h2-h3; a2=r+1-2*h1
            if not(len(c)==2 and len(ds)==1 and b==cc==ds[0] and 2*(a2+b)>=r and 4*(h3+cc)<=r): bad+=1; print("6.2",r,lev,ds,c)
    if r>R2: continue
    for x in range(1,r+1):
        for y in range(x+1,r+1):
            for z in range(y+1,r+1):
                W=(x,y,z)
                for w in range(1,(r+1)//2+1):
                    v=r+1-w
                    if w==v or w in W or v in W: continue
                    f=lambda u:sorted(abs(u-t) for t in W if abs(u-t)<=sh)
                    if rv(W)==W or f(w)!=f(v): continue
                    rest63+=1
                    lv=sorted(min(t,r+1-t) for t in W); h=lv[0]; cc=lv[1]-lv[0]; b=lv[2]-lv[1]
                    # order by depth: w1 level lv[2], w2 lv[1], w3 lv[0]
                    if 2*lv[2]==r+1: # a=0: gap in the printed proof, closed by the triton B_{b,c/2:d4+1,d4+1,2 or 3}
                        gap+=1; D=[W[1]-W[0],W[2]-W[1],W[2]-W[0]]
                        if not(cc%2==0 and w==lv[1]-cc//2 and (r+1)//2 in W and lv[1]+r+1-lv[0] in (W[0]+W[2],2*(r+1)-W[0]-W[2]) and D.count(b)==1 and 2*(b+cc//2)<=r-3): bad+=1; print("6.3 a=0",r,W,w)
                        continue
                    if b%2: bad+=1; print("6.3 odd b",r,W,w); continue
                    L=b//2+cc
                    def cnt(u):
                        return any(s+d*L in W and 1<=s+d*(L+h)<=r for s in W+(u,) for d in(-1,1))
                    ok=cnt(w)!=cnt(v)
                    for d4 in range(3,12):
                        for SS in(4*d4-5,4*d4-4): ok&= L+h+2*d4<=(r+SS+2)//2+1
                    if not ok: bad+=1; print("6.3",r,W,w)
print("r<=",R,R2,"residual 6.2:",rest62,"residual 6.3:",rest63,"(of these a=0:",gap,") bad:",bad)
