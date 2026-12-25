import pickle,itertools as I,numpy as np
R5=pickle.load(open('/root/lab/tmp/pat5.pkl','rb')); R6=pickle.load(open('/root/lab/tmp/pat6.pkl','rb'))
T5=list(I.combinations(range(5),3));I5={t:a for a,t in enumerate(T5)};T6=list(I.combinations(range(6),3));I6={t:a for a,t in enumerate(T6)}
sl=np.zeros(len(R5))
for l in open('/root/lab/tmp/f5.sol'):
    s=l.split()
    if len(s)==5 and s[0]=='2' and s[1]=='4' and int(s[2])<=len(R5) and s[2]==s[3]: sl[int(s[2])-1]=float(s[4])
print('tight 5-classes',(sl<1e-5).sum())
D={}
for q,h in enumerate(R5):
    for p in I.permutations(range(5)):
        r=[0]*10;pp=p+(-1,)
        for a,t in enumerate(T5): r[I5[tuple(sorted(p[v] for v in t))]]=pp[h[a]]
        D[tuple(r)]=q
s6=np.zeros(len(R6))
for v in range(6):
    S=[x for x in range(6) if x!=v]; inv={x:i for i,x in enumerate(S)};inv[-1]=-1;ids=[I6[tuple(S[i] for i in t)] for t in T5]
    s6+=[sl[D[tuple(inv[h[i]] for i in ids)]] for h in R6]
s6/=6; print(np.sort(s6)[[0,10,100,500,1000,2000,4000,8000,20000]],(s6<1e-6).sum())
o=np.argsort(s6)[:4000]; np.save('/root/lab/tmp/act6.npy',np.sort(o)); np.save('/root/lab/tmp/s6.npy',s6)
