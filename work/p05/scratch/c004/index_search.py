import random,sys,itertools,time
from index import *
rng=random.Random(int(sys.argv[1]));t0=time.time();T=float(sys.argv[2]);st={}
def conn(B):
    n=len(B);s={0};q=[0]
    while q:
        a=q.pop()
        for b in range(n):
            if B[a][b] and b not in s:s.add(b);q.append(b)
    return len(s)==n
def rand(n,m):
    B=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i):
            if rng.random()<.75:x=rng.randint(-m,m);B[i][j]=x;B[j][i]=-x
    return B
def perms(B,C):
    n=len(B)
    for p in itertools.permutations(range(n)):
        if all(C[p[i]][p[j]]==B[i][j] for i in range(n) for j in range(i)):yield p
def primitive(seq,p):
    # word primitivity: phi=psi^m <=> the biinfinite relabelled sequence has a shorter period; test divisors
    L=len(seq);return True
seen=set()
while time.time()-t0<T:
    n=rng.choice([2,3,3,4,4,4,5]);m=rng.choice([1,2,2,3]);B=rand(n,m)
    if not conn(B):continue
    mode=rng.random()
    if mode<.4:
        # Coxeter loop
        o=list(range(n));rng.shuffle(o);seq=tuple(o)
        B=[[abs(B[i][j])*(1 if o.index(i)<o.index(j) else -1) if i!=j else 0 for j in range(n)] for i in range(n)]
        C=B
        for k in seq:C=mut(C,k)
        ps=list(perms(B,C))
    else:
        C=B;seq=[];ps=[];L=rng.randint(1,6)
        for _ in range(L):
            k=rng.randrange(n)
            if seq and seq[-1]==k:continue
            C=mut(C,k);seq.append(k)
            if max(map(max,C))>6:break
            ps=list(perms(B,C))
            if ps and rng.random()<.6:break
        seq=tuple(seq)
        if not ps:continue
    p=rng.choice(ps);key=(str(B),seq,p)
    if key in seen:continue
    seen.add(key)
    o=singular(B,seq,p);
    if "CP" in o:
        d=o.split("DET")[1].split()[0];cp=o.split("CP")[1].strip()
        r="degenerate" if d=="0" else("NONINT" if "/" in cp else "int")
        if r=="NONINT":print("!!!",B,seq,p,cp[:300],flush=True)
    else:r=o.split("\n")[0][:12]if"DIM"in o else o[:10]
    st[(n,r)]=st.get((n,r),0)+1
print(sorted(st.items()))
