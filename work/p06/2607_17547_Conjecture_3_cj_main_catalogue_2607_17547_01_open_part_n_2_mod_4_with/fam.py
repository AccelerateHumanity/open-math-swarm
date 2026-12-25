# The two families.  n = 28+4m (head A,A,C: 11 rows) and n = 30+4m (head B,B,A: 12 rows), m >= 0.
# After the head come 17 resp. 18 zero rows, then 4m bulk rows (+2 on odd columns / 0 / -2 on odd columns / 0).
A=([[0,1,3,0,0],[0,1,1,2,0],[1,-2,-2,-1,0],[-1,0,-2,-1,0]],[(0,2),(0,2),(0,-2),(0,-2)])
B=([[0,1,2,0,3,0],[1,2,0,2,0,1],[-1,0,-2,0,-2,-1],[0,-3,0,-2,-1,0]],[(0,2),(2,0),(0,-2),(-2,0)])
C=([[0,2],[1,-1],[-1,-1]],[(0,2),(0,0),(0,-2)])
SPEC={'A':(2,0),'B':(0,4),'C':(1,0)}
BL={'A':A,'B':B,'C':C}
Z={28:0,30:0}   # number of zero rows before the head
CFG={28:[('A',0),('A',6),('C',12)],30:[('B',0),('B',6),('A',12)]}
def head(n0):
    out=[([],(0,0),0)]*Z[n0]
    for nm,w in CFG[n0]:
        t,per=BL[nm]
        for i in range(len(t)): out.append((t[i],per[i],w))
    return out
def specials(n0):
    r=Z[n0];o=[]
    for nm,w in CFG[n0]:
        a,b=SPEC[nm];o.append((r+a,w+b));r+=len(BL[nm][0])
    return o
HEAD={n0:head(n0) for n0 in CFG}
def delta(n0,m,a,b):
    H=HEAD[n0];h=len(H)
    if a<h:
        t,per,w=H[a]
        if w<=b<w+len(t): return t[b-w]
        return per[(b-w)%2]
    if a>=n0 and b%2==1: return (2,0,-2,0)[(a-n0)%4]
    return 0
def check(n0,m):
    n=n0+4*m
    L=[[(a+b+delta(n0,m,a,b))%n for b in range(n)] for a in range(n)]
    ok=all(len(set(r))==n for r in L) and all(len({L[a][b] for a in range(n)})==n for b in range(n))
    D=[[delta(n0,m,a,b) for b in range(n)] for a in range(n)]
    mx=sum(max(r) for r in D);mn=sum(min(r) for r in D)
    sp=all(D[a][b]==max(D[a]) and D[a].count(max(D[a]))==1 for a,b in specials(n0))
    return ok and mx==n//2+1 and mn>-n//2 and sp
if __name__=='__main__':
    for n0 in CFG: print(n0,specials(n0),[check(n0,m) for m in range(12)])
