# Independent recheck. (1) every tiling by 7 rectangles, as a tiling of the W x H grid of its distinct
# coordinates (all order types, coincidences and crosses allowed), contains F, P, S or B.
# (2) algebra. (3) Pell family by direct unit-free tiling check. (4) numerical search near the exact solution, layout B.
import itertools, math, collections
from fractions import Fraction
def tilings(W,H,N):
    occ=[[0]*W for _ in range(H)]; R=[]; out=[]
    def rec(left):
        if left==0:
            if len(R)==N and len({r[0] for r in R})==W and len({r[1] for r in R})==H: out.append(frozenset(R))
            return
        if len(R)>=N or left<N-len(R): return
        y,x=next((y,x) for y in range(H) for x in range(W) if not occ[y][x])
        w=1
        while x+w<=W and not occ[y][x+w-1]:
            for h in range(1,H-y+1):
                for j in range(y,y+h):
                    for i in range(x,x+w): occ[j][i]=1
                R.append((x,y,x+w,y+h)); rec(left-w*h); R.pop()
                for j in range(y,y+h):
                    for i in range(x,x+w): occ[j][i]=0
            w+=1
    rec(W*H); return out
def syms(T,W,H):
    for fx,fy,sw in itertools.product((0,1),repeat=3):
        S=[]
        for (a,b,c,d) in T:
            if fx: a,c=W-c,W-a
            if fy: b,d=H-d,H-b
            if sw: a,b,c,d=b,a,d,c
            S.append((a,b,c,d))
        yield (set(S),H,W) if sw else (set(S),W,H)
def F(T): return any((a[2]==b[0] and a[1]==b[1] and a[3]==b[3]) or (a[3]==b[1] and a[0]==b[0] and a[2]==b[2]) for a in T for b in T)
def P0(T):
    for A in T:
        for C in T:
            x0,y0,x2,y1=A; x1,y2,x3,y3=C
            if {(x2,y0,x3,y2),(x0,y1,x1,y3)}<=T: return True
    return False
def S0(T,W,H):
    for A in T:
        if A[:2]!=(0,0): continue
        p,y2=A[2:]
        for C in T:
            m,y4,q,y5=C
            if {(p,0,W,y4),(0,y5,q,H),(q,y4,W,H),(m,y2,p,y4)}<=T: return True
    return False
def B0(T,W,H):
    for A in T:
        if A[:2]!=(0,0): continue
        a,f=A[2:]
        for r in T:
            if r[0]==a and r[3]==f:
                d,b=r[1],r[2]
                for u in T:
                    if u[2:]==(W,H):
                        c,e=u[:2]
                        if {(a,0,W,d),(0,f,c,H),(b,d,W,e),(b,e,c,f)}<=T: return True
    return False
for N in range(2,8):
    ct=collections.Counter(); bad=[]
    for W in range(1,N+1):
        for H in range(1,N+1):
            if W*H<N: continue
            for T in tilings(W,H,N):
                ct['all']+=1; ct['maxW+H']=max(ct['maxW+H'],W+H)
                if F(T): ct['F']+=1; continue
                k=[any(P0(s) for s,_,_ in syms(T,W,H)),any(S0(*s) for s in syms(T,W,H)),any(B0(*s) for s in syms(T,W,H))]
                ct['noF']+=1; ct['P,S,B='+str(k)]+=1
                if not any(k): bad.append(T)
    print(N,dict(ct),'UNCLASSIFIED',len(bad),flush=True)
import sympy as sp
n,a,b,c,d,e,f,A,B_,C_,D,E,G=sp.symbols('n a b c d e f A B C D E G')
def WH(a,b,c,d,e,f,n): return [(n-a,d),(a,f),(c,n-f),(n-c,n-e),(n-b,e-d),(b-a,f-d),(c-b,f-e)]
X=WH(a,b,c,d,e,f,n);Y=WH(A,B_,C_,D,E,G,n)
print('sum w h = n^2:',sp.expand(sum(w*h for w,h in X)-n**2)==0,' sum u v = 0:',sp.expand(sum((w-W)*(h-H) for (w,h),(W,H) in zip(X,Y)))==0)
r=sp.sqrt(19); ex=[(7-r)/15,sp.Rational(2,5),(7+r)/15,(8-r)/21,(13-r)/21,(7+r)/14]
print('exact areas:',[sp.simplify(w*h) for w,h in WH(*ex,1)],'min used side*7:',min(float(7*z) for z in (ex[5],1-ex[2]+0,1-ex[5],1-ex[0],ex[4]-ex[3],1-ex[1])))
q,t=sp.symbols('q t'); p=WH(14*t,42*q,0,10*t+5*q,0,105*q-15*t,105*q)
print('A6-A2:',sp.factor(p[5][0]*p[5][1]-p[1][0]*p[1][1]),' 2Q-((2t-7q)^2-19q^2)=',sp.expand(2*(15*q**2-14*q*t+2*t**2)-(2*t-7*q)**2+19*q**2))
def tile_ok(n,co):
    a,b,c,d,e,f=co
    R=[(a,0,n,d),(0,0,a,f),(0,f,c,n),(c,e,n,n),(b,d,n,e),(a,d,b,f),(b,e,c,f)]
    dis=all(min(r[2],s[2])<=max(r[0],s[0]) or min(r[3],s[3])<=max(r[1],s[1]) for r,s in itertools.combinations(R,2))
    ar=[(r[2]-r[0])*(r[3]-r[1]) for r in R]
    sd={tuple(sorted((r[2]-r[0],r[3]-r[1]))) for r in R}
    return dis and sum(ar)==n*n and min(min(s) for s in sd)>0 and len(sd)==7, max(ar)-min(ar)
Q,v=3,5
for _ in range(6):
    u=3*Q-v; co=(14*u,42*Q,56*Q+14*v,5*(Q+2*u),5*(6*Q+2*u),15*(4*Q+v))
    print('Pell n=',105*Q,tile_ok(105*Q,co),'eq',9*Q*Q==2*v*v+2*Q*v+1); Q,v=209*Q+78*v,351*Q+131*v
# numerical: coordinates within 1 of the exact solution, all n in a window above 10^6 plus the Pell range
fl=[float(z) for z in ex]; best=[]
for n0 in list(range(10**6,10**6+3000))+[106785]:
    opts=[[math.floor(z*n0),math.floor(z*n0)+1] for z in fl]
    best.append((min(max(x)-min(x) for co in itertools.product(*opts) for x in [[w*h for w,h in WH(*co,n0)]]),n0))
print('smallest rounded defects',sorted(best)[:4])
