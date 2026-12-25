import sys
from itertools import combinations_with_replacement as cw
def cds(l):
    m=len(l);D=max(m,l[0])
    # tail[i][j]= cells outside first i rows, j cols
    pts={}
    for i in range(m+1):
        for j in range(l[0]+1):
            t=sum(max(0,x-j) for x in l[i:]); d=i+j
            if t<pts.get(d,10**9): pts[d]=t
    S=[min(d*k+t for d,t in pts.items()) for k in range(D+1)]
    assert S[D]==sum(l)
    return [S[k+1]-S[k] for k in range(D)]
def two(d):
    n=len(d)
    for a in range(n+1):
        if (a==0 or d[0]-d[a-1]<=1) and (a==n or d[a]-d[-1]<=1): return True
    return False
for n in range(5,10):
    tot=T=L=TL=five=new=0
    for c in cw(range(n+1),n):
        l=[x for x in sorted(c,reverse=True) if x]
        if not l: continue
        d=cds(l);t=two(d);u=len(set(d))<=2;f=len(set(l))<=5
        tot+=1;T+=t;L+=u;TL+=(u and not t);five+=f;new+=(t and not u and not f)
    print(n,tot,"thm1",T,"<=2 CDS values (FF/Lemma5)",L,"of these not thm1",TL,"<=5 row lengths",five,"thm1 only",new,flush=True)
