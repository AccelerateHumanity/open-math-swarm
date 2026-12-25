import pickle,sys
from math import gcd
from functools import reduce
G=pickle.load(open('gadgets.pkl','rb'))
K=int(sys.argv[1]); LM=int(sys.argv[2])
def comp(h): # k with h1*k2-h2*k1=1
    h1,h2=h
    for k1 in range(0,h1):
        if (1+h2*k1)%h1==0: return (k1,(1+h2*k1)//h1)
H=[(a,b) for b in range(1,K+1) for a in range(1,b+1) if gcd(a,b)==1]
k={h:comp(h) for h in H}; Hs=set(H)
T={}  # (h',d') -> list of (mu, c*d residue, (h,d), M)
for (p,q,r,t) in G:
    det=p*t-q*r
    if det==0: continue
    for h in H:
        x,y=p*h[0]+q*h[1], r*h[0]+t*h[1]; mu=gcd(x,y); h2=(x//mu,y//mu)
        if h2 not in Hs or abs(det)!=mu or mu<2 or LM%mu: continue
        lam=det//mu; kk=k[h]; z=(p*kk[0]+q*kk[1], r*kk[0]+t*kk[1]); k2=k[h2]
        # z = c h2 + lam k2
        c=(z[0]-lam*k2[0])//h2[0]; assert (c*h2[0]+lam*k2[0],c*h2[1]+lam*k2[1])==z
        for d in (1,-1): T.setdefault((h2,lam*d),[]).append((mu,c*d,(h,d),(p,q,r,t)))
S=set(T); print(len(H),'h; states',len(S),'trans',sum(map(len,T.values())))
def unc(s,S):
    u=bytearray(b'\1'*LM)
    for mu,c,o,M in set((a,b%a,o,0) for a,b,o,_ in T[s] if o in S): u[c%mu::mu]=bytes(LM//mu)
    return sum(u)
print(sorted((unc(s,S)/LM,s) for s in S)[:12])
while 1:
    bad={s for s in S if unc(s,S)}
    if not bad: break
    S-=bad; print('removed',len(bad),'left',len(S))
print('SURVIVORS',sorted(S)[:60])
pickle.dump((S,T,k,LM),open('cover.pkl','wb'))
S=set(T)
print([(s,round(unc(s,S)/LM,4)) for s in sorted(S,key=lambda s:(s[0][1],s)) if s[1]==1 and s[0][1]<=13])
