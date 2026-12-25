# 2608.30002: test Conj 9.1, 9.3, 9.5
from fractions import Fraction
from math import comb
import sys
N=int(sys.argv[1]); M=int(sys.argv[2])
C=lambda n,j: comb(n,j) if 0<=j<=n else 0
def B(k): return Fraction(k*k+k+2,2*(k+1)*(2*k+1))*comb(3*k,k)
def Q(k):
    if k==0: return 1
    s=comb(2*k,k)//(k+1)
    for b in range(1,k):
        E=[C(r+b-1,b-1)-C(r+b-1,b-2) for r in range(b,k)]
        for c in range(b+1):
            H=C(2*k-b-c,k-b)-C(2*k-b-c,k-b-1)
            s+=H*sum(e*C(k-1-r+c,c) for r,e in zip(range(b,k),E))
    return s
def sfrac(a,nm):
    # qd / continued fraction coefficients through series: a = a0/(1-al1 z/(1-...))
    n=len(a); f0=[Fraction(1)]+[Fraction(0)]*(n-1); f1=[Fraction(x)/a[0] for x in a]
    al=[]
    # F_i = 1/(1-al z F_{i+1}); use recurrence of numerators g_{i-1}-g_i = -al z g_{i+1}
    g0,g1=f0,f1
    for i in range(1,n):
        d=[y-x for x,y in zip(g0,g1)][1:]
        if d[0]==0: al.append(Fraction(0));break
        al.append(d[0]); g0,g1=g1[:len(d)],[x/d[0] for x in d]
    print(nm,"neg indices",[i+1 for i,x in enumerate(al) if x<0][:10],"n",len(al)); print([round(float(x),4) for x in al[:12]],[round(float(x),5) for x in al[-6:]])
qs=[Q(k) for k in range(N+1)]; print(qs[:8])
sfrac([B(k) for k in range(N+1)],"B"); sfrac(qs,"Q")
print([ (k,qs[k]/qs[k-1]) for k in (10,20,N)])
def pol(k,cls):
    S=1<<(3*k*2+8) ; sh=3*k*2+8   # packed polynomial in x
    # state (a,b,c,last,flag); flag for Q: a 3 and later a 2 seen; for B 231: a 2..3 seen then no 1
    cur={(0,0,0,1,0):1}
    for _ in range(3*k):
        nx={}
        for (a,b,c,l,f),v in cur.items():
            for t in (1,2,3):
                A,Bb,Cc=a+(t==1),b+(t==2),c+(t==3)
                if A>k or Bb>A or Cc>Bb: continue
                g=f
                if t==1 and f: continue
                if cls=='Q' and t==2 and c>0: g=1
                if cls=='B' and t==3 and b>0: g=1
                if g and A<k: continue
                key=(A,Bb,Cc,t,g); w=v<<sh if t<l else v
                nx[key]=nx.get(key,0)+w
        cur=nx
    v=sum(cur.values()); out=[]
    while v: out.append(v&(S-1)); v>>=sh
    return out
import sympy
x=sympy.symbols('x')
for k in range(1,M+1):
    b=pol(k,'B'); q=pol(k,'Q'); assert sum(b)==B(k) and sum(q)==qs[k]
    if k<5: print(b,q)
    lc=lambda p: all(p[i]**2>=p[i-1]*p[i+1] for i in range(1,len(p)-1))
    rr=None
    if k<=45: rr=sympy.Poly(b[::-1],x).count_roots()==len(b)-1
    if not(lc(b) and lc(q) and rr is not False) or k%5==0: print(k,"Blc",lc(b),"Qlc",lc(q),"Brr",rr,flush=True)
