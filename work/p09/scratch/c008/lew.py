# hill climb for violations of Lew's conjecture, r=2,3
import numpy as np,itertools,random,sys,math,time
random.seed(int(sys.argv[1]));r=int(sys.argv[2]);n=int(sys.argv[3]);T=time.time()
F=list(itertools.combinations(range(n),r+1));ix={f:i for i,f in enumerate(itertools.combinations(range(n),r))}
D=np.zeros((len(ix),len(F)))
for j,f in enumerate(F):
    for t in range(r+1): D[ix[f[:t]+f[t+1:]],j]=(-1)**t
G=D.T@D
ls=np.arange(1,len(F)+1);c=ls*(ls-1)/2+r*ls
def sc(S):
    e=np.linalg.eigvalsh(G[np.ix_(S,S)])[::-1];v=np.cumsum(e)-len(S)-c[:len(S)]
    return v
best=-9;H={}
while time.time()-T<float(sys.argv[4]):
    L=random.randint(2,min(14,len(F)))-1
    S=[i for i in range(len(F)) if random.random()<random.choice([.2,.5,.8])] or [0]
    f=lambda S: sc(S)[min(L,len(S)-1)] if len(S)>L else -99
    cur=f(S);t=.5
    for it in range(1500):
        i=random.randrange(len(F));S2=sorted(set(S)^{i})
        if random.random()<.4:S2=sorted(set(S2)^{random.randrange(len(F))})
        if not S2:continue
        v=f(S2);
        if v>=cur or random.random()<math.exp((v-cur)/t):S,cur=S2,v
        t=max(t*.996,.005)
        if cur>1e-6:print("VIOLATION",L+1,cur,[F[i] for i in S]);sys.exit()
    if cur>H.get(L+1,-99):H[L+1]=cur
print(r,n,{k:round(H[k],3) for k in sorted(H)})
