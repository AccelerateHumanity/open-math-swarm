import pickle,sys
def hs(lam,k):
    lam=list(lam)+[0]
    def rec(i,k):
        if i==len(lam)-1:
            if k==0: yield ()
            return
        for r in range(0,min(k,lam[i]-lam[i+1])+1):
            for t in rec(i+1,k-r): yield (lam[i]-r,)+t
    for t in rec(0,k): yield tuple(x for x in t if x)
G={m:{l:v[0] for l,v in pickle.load(open(f"/root/lab/tmp/saxlC_{m}.pkl","rb")).items()} for m in range(3,8)}
C={m:{l:v[1] for l,v in pickle.load(open(f"/root/lab/tmp/saxlC_{m}.pkl","rb")).items()} for m in range(3,8)}
from math import prod,sqrt
for m in range(4,8):
    bad=0;eq=[];rat=[]
    for l,g in G[m].items():
        s=sum(G[m-1][e] for e in hs(l,m))
        if s>g: bad+=1
        if s==g: eq.append(l)
        if s: rat.append((g/s,l,g,s))
    print(m,"violations",bad,"eq",eq[:12]); rat.sort(); print(rat[:8])
    print("max chi",max(map(abs,C[m].values())),"sqrt z",sqrt(prod(range(2*m-1,0,-4))))
