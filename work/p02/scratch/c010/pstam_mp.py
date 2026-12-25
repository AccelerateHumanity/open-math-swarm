# high-precision p-Stam check with multi-scale roots
import mpmath as mp, random, math, time
mp.mp.dps=60; random.seed(5)
def conv(a,b):
    n=len(a)
    def co(r):
        c=[mp.mpf(1)]
        for x in r:
            c=[ (c[i] if i<len(c) else 0)-(x*c[i-1] if i>0 else 0) for i in range(len(c)+1)]
        return c
    A,B=co(a),co(b); f=[mp.factorial(i) for i in range(n+1)]
    C=[sum(f[n-i]*f[n-k+i]/(f[n]*f[n-k])*A[i]*B[k-i] for i in range(k+1)) for k in range(n+1)]
    r=mp.polyroots(C,maxsteps=400,extraprec=300); return sorted(mp.re(x) for x in r)
def Phi(x,p):
    return sum(abs(sum(1/(x[i]-x[j]) for j in range(len(x)) if j!=i))**p for i in range(len(x)))
def rel(ga,gb,p):
    def R(g):
        r=[mp.mpf(0)]
        for t in g: r.append(r[-1]+t)
        m=sum(r)/len(r); return [x-m for x in r]
    a,b=R(ga),R(gb); c=conv(a,b); e=-1/(mp.mpf(p)-1)
    A,B,Cc=[Phi(v,p)**e for v in(a,b,c)]
    return 1-(A+B)/Cc
T=time.time(); 
for n in (3,4,5,6):
  for p in ('1.05','1.3','1.6','1.9'):
    p=mp.mpf(p); best=(mp.mpf(9),None); t0=time.time()
    while time.time()-t0<22:
        s=random.choice([.5,2,4]); z=[random.gauss(0,s) for _ in range(2*n-2)]
        try: v=rel([mp.e**t for t in z[:n-1]],[mp.e**t for t in z[n-1:]],p)
        except Exception: continue
        st=1.
        for _ in range(60):     # local descent
            if time.time()-t0>22: break
            z2=[t+random.gauss(0,st) for t in z]
            if max(z2)-min(z2)>14: continue
            try: v2=rel([mp.e**t for t in z2[:n-1]],[mp.e**t for t in z2[n-1:]],p)
            except Exception: continue
            if v2<v: v,z=v2,z2
            else: st*=.93
        if v<best[0]: best=(v,z)
    print(n,mp.nstr(p,3),mp.nstr(best[0],6),[round(t,2) for t in best[1]],flush=True)
