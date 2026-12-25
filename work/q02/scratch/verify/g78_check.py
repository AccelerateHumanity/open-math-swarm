# Independent check. (a) Prop 1 on exact interval unions; (b) Prop 2: Y and (*) for random connected cap chains on S^2;
# (c) small random search with quaternions, tubes/balls, products recomputed by brute sampling on known elements.
import numpy as np
rng=np.random.default_rng(78); pi=np.pi
cap=lambda r:(1-np.cos(r))/2
def meas(I):
    I=sorted(I); t=0; e=0
    for a,b in I:
        a=max(a,e)
        if b>a: t+=cap(b)-cap(a); e=b
    return t
worst=9
for _ in range(60000):
    k=rng.integers(1,5); c=rng.uniform(0,pi,k); h=rng.exponential(rng.choice([.05,.3,.8]),k)
    S=[(max(0,x-y),min(pi,x+y)) for x,y in zip(c,h)]
    P=[]
    for a,b in S:
        for p,q in S:
            lo=max(0,a-q,p-b)          # inf |x-y|
            s0,s1=a+p,b+q              # x+y range; sup of min(s,2pi-s)
            hi=pi if s0<=pi<=s1 else (s1 if s1<pi else 2*pi-s0)
            P.append((lo,hi))
    m=meas(S); r=meas(P)-min(1,4*m*(1-m)) if m<.5 else meas(P)-1
    worst=min(worst,r)
print('Prop1 min(mu(A^2)-bound)',worst)
# Prop 2: Omega = chain of overlapping caps (+ thin arcs), Y by exact formula: y in Y iff
# {d(y,p):p in Omega} meets D={d(u,q)}; both intervals by connectedness.
def unit(n): v=rng.normal(size=(n,3)); return v/np.linalg.norm(v,axis=1)[:,None]
_i=np.arange(400000)+.5;_z=1-2*_i/4e5;_f=pi*(1+5**.5)*_i;H=np.stack([np.sqrt(1-_z*_z)*np.cos(_f),np.sqrt(1-_z*_z)*np.sin(_f),_z],1)
def rngd(Y,C,R):
    d=np.arccos(np.clip(Y@C.T,-1,1)); return np.maximum(0,d-R).min(1),np.where(d+R>pi,pi,d+R).max(1)
w1=w2=9;n=0; close=[]
for _ in range(1500):
    k=rng.integers(1,30); sc=rng.choice([.1,.4,1.]); R=np.empty(k);C=np.empty((k,3)); C[0]=unit(1)[0]; R[0]=rng.exponential(sc)+.01
    for i in range(1,k):
        j=rng.integers(i) if rng.random()<.3 else i-1
        R[i]=rng.exponential(sc)*rng.random()+.01
        v=unit(1)[0]; v-=v@C[j]*C[j]; v/=np.linalg.norm(v); t=min(pi,.95*(R[i]+R[j])); C[i]=np.cos(t)*C[j]+np.sin(t)*v
    u=unit(1) if rng.random()<.6 else C[:1]*rng.choice([-1,1])
    lo,hi=rngd(H,C,R); m=(lo<=0).mean()
    if not .005<m<.5: continue
    a,b=rngd(u,C,R); a=a[0];b=b[0]
    y=((lo<b)&(hi>a)).mean(); n+=1
    w1=min(w1,y-4*m*(1-m)); close.append(y/(4*m*(1-m)))
    th=np.arccos(1-2*m)
    for al in rng.uniform(a,min(b,pi),3):
        w2=min(w2,y-(cap(min(pi,th+al))-cap(max(0,al-th))))
print('Prop2 n',n,'min diff',w1,'min diff (*)',w2,'min ratio',min(close))
