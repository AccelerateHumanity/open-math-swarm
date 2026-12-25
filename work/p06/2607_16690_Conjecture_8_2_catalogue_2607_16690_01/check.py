# Checks the run-length step lemma and the conjecture for ALL gap-free sequences, i.e. all
# compositions (m_1..m_k) of T, T<=17 (so all distinct partitions pi with pi_1<=17), and random larger ones.
import random, itertools
def cands(m):
    k=len(m);P=[sum(m[i:]) for i in range(k)]
    return [((P[i]-1)//m[i]+1+i,(P[i]-1)%m[i]+1) for i in range(k)]
def inverse(m):            # paper's inverse map; positions x=(part+1)/2
    f={}
    for i,c in enumerate(m,1):
        for _ in range(c):
            occ=sorted(x for x in f if f[x]>0); mv=[]
            last=-9
            if i%2: mv.append(0); last=0
            for x in occ:
                if x!=last+1 or last<0: mv.append(x); last=x
            for x in mv:
                if x: f[x]-=1
                f[x+1]=f.get(x+1,0)+1
    N=max(x for x in f if f[x]); return N,f[N]
def step(m):               # run lengths of the next level: m'_i=m_{i+1}-d_{i+1}+d_i
    k=len(m);h=0;d=[0]*(k+2);M=[0]+list(m)+[0]
    for i in range(1,k+1):
        if i%2: h+=M[i]
        else: d[i]=max(0,M[i]-h); h=max(0,h-M[i])
    r=[M[i+1]-d[i+1]+d[i] for i in range(1,k+1)]
    while r and r[-1]==0: r.pop()
    assert all(r); return r
def test(m):
    v=max(cands(m)); assert inverse(m)==v,(m,v,inverse(m))
    s=step(m)
    if s: w=max(cands(s)); assert (w[0]+1,w[1])==v,(m,s)
    else: assert len(m)==1
n=0
for T in range(1,18):
    for b in range(1<<(T-1)):
        m=[1]
        for i in range(T-1):
            if b>>i&1: m.append(1)
            else: m[-1]+=1
        test(m); n+=1
for _ in range(20000):
    test([random.randint(1,random.choice([3,10,40])) for _ in range(random.randint(1,10))]); n+=1
print("ok",n)
