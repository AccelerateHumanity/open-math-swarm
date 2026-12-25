# Exact / random checks of the finite lemmas used in writeup.md
import itertools, math, random
random.seed(1)
def comps(vs, edges):
    p={v:v for v in vs}
    def f(x):
        while p[x]!=x: x=p[x]
        return x
    for a,b in edges:
        a,b=f(a),f(b)
        if a!=b: p[a]=b
    return {v:f(v) for v in vs}
# Lemma 5: E[2^{-(|S|-1)} exp(w(S,S^c)/2)] <= 1
worst=0
for t in range(150):
    n=random.choice([3,4,5]); E=list(itertools.combinations(range(n),2))
    sc=random.choice([.1,1,4]); w={e:random.expovariate(1)*sc*(random.random()<.7) for e in E}
    tot=0
    for m in range(2**len(E)):
        op=[e for k,e in enumerate(E) if m>>k&1]; pr=1
        for k,e in enumerate(E): pr*= (1-math.exp(-w[e])) if m>>k&1 else math.exp(-w[e])
        if pr==0: continue
        c=comps(range(n),op); S={v for v in range(n) if c[v]==c[0]}
        cut=sum(w[e] for e in E if (e[0] in S)!=(e[1] in S))
        tot+=pr*2.0**(-(len(S)-1))*math.exp(cut/2)
    worst=max(worst,tot)
print("Lemma 5 max (must be <=1):",worst); assert worst<=1+1e-9
# free-energy lemma on intervals; wired version; derivative formula; monotonicity in the volume
def fk(vs,J,beta,q):
    E=list(J); Z=0; mar=dict.fromkeys(E,0.0)
    for m in range(2**len(E)):
        op=[e for k,e in enumerate(E) if m>>k&1]
        W=q**len(set(comps(vs,op).values()))
        for e in op: W*=math.exp(beta*J[e])-1
        Z+=W
        for e in op: mar[e]+=W
    return Z,{e:mar[e]/Z for e in E}
def Jint(a,b): return {(i,j):1/(i-j)**2 for i in range(a,b) for j in range(i+1,b)}
for q in (1,1.5,2,3):
  for beta in (.3,1,2):
    Z3,m3=fk(range(3),Jint(0,3),beta,q); Z6,m6=fk(range(6),Jint(0,6),beta,q)
    cross=sum(1/(i-j)**2 for i in range(3) for j in range(3,6))
    F=math.log(Z6)-2*math.log(Z3); assert -1e-9<=F<=beta*cross+1e-9
    h=1e-5; num=(math.log(fk(range(3),Jint(0,3),beta+h,q)[0])-math.log(fk(range(3),Jint(0,3),beta-h,q)[0]))/2/h
    ana=sum(v/(1-math.exp(-beta*v))*m3[e] for e,v in Jint(0,3).items()); assert abs(num-ana)<1e-5
    assert all(m6[e]>=m3[e]-1e-12 for e in m3)
    Jw=dict(Jint(0,4))
    for x in range(4): Jw[(x,'g')]=sum(1/(x-y)**2 for y in list(range(-400,0))+list(range(4,400)))
    Zw,mw=fk(list(range(4))+['g'],Jw,beta,q); Z4,m4=fk(range(4),Jint(0,4),beta,q)
    r=math.log(Zw/(q*Z4)); assert -1e-9<=r<=beta*sum(v for e,v in Jw.items() if e[1]=='g')+1e-9
    assert all(mw[e]>=m4[e]-1e-12 for e in m4)
print("free-energy lemma ok")
# Lemma 6 (potential decomposition) and thin-set energy
for t in range(300):
    L=2**random.randint(5,9); a=-random.randint(L,2*L); b=random.randint(L,2*L); i2=random.randint(1,3)
    i1=max(i for i in range(20) if 2**(i+1)<=L)
    dens=random.choice([.01,.1,.5,1]); D={u for u in range(a,b) if random.random()<dens*(random.random()<.8)}
    pot=sum(1/(u-a+1)+1/(b-u) for u in D)
    near=sum(1/(b-u) for u in D if b-u<2**i2)+sum(1/(u-a+1) for u in D if u-a<2**i2)
    lam=sum(sum(1 for u in D if 2**i<=b-u<2**(i+1))+sum(1 for u in D if 2**i<=u-a<2**(i+1)) for i in []) 
    lam=sum((sum(1 for u in D if 2**i<=b-u<2**(i+1))+sum(1 for u in D if 2**i<=u-a<2**(i+1)))/2**i for i in range(i2,i1+1))
    assert pot<=16+near+lam+1e-9
    ext=sum(sum(1/m**2 for m in range(b-u,b-u+3000))+sum(1/m**2 for m in range(u-a+1,u-a+3000)) for u in list(D)[:3])
    assert ext<=2*sum(1/(u-a+1)+1/(b-u) for u in list(D)[:3])+1e-9
print("potential decomposition ok")
# one-sided maximal inequality with constant 1
for t in range(300):
    N=200; D=[random.random()<random.choice([.02,.1,.4]) for _ in range(N)]; c=random.choice([.1,.3,.6])
    T=0
    for bb in range(1,N+1):
        s=0
        for n in range(1,bb+1):
            s+=D[bb-n]
            if s>=c*n: T+=1; break
    assert T<=sum(D)/c+1e-9
print("maximal inequality ok")
# double integral and recursion of the coarse renormalization
for K in (1,5):
  for R in (10,300):
    s=sum(1/(7*K+r+s_)**2 for r in range(1,R+1) for s_ in range(1,R+1)); assert s>=math.log((9*K+R)/(18*K))-1e-9
v=1e-5
for n in range(1,2000):
    r=((n+1)/n)**6; v=r/100*v+2*r*r*v*v; assert v<=1e-5
print("recursion ok; all checks passed")
