import pickle,sys,subprocess,itertools,numpy as np
from itertools import combinations,permutations
from math import comb
T='/root/lab/tmp/f57/'
d=pickle.load(open(T+'data.pkl','rb'))
r=[z.real for z in np.roots([162,-33,248,-341,142,-13]) if abs(z.imag)<1e-12 and abs(z-.1264)<.001][0]
al=r; be=-(27/1771)*al**4-(151/3542)*al**3-(1607/10626)*al**2-(320/759)*al+3835/5313
lam=-(36031628837696693165/198512458926872706)*al**4+(97077727483421103955/297768688390309059)*al**3-(505067184288007657625/2382149507122472472)*al**2+(4815168475066367665/85076768111516874)*al-10122272828133955255/2382149507122472472
def rooted(k,M,fl,s):
    """list of (c, vector)"""
    pk=list(combinations(range(k),2)); E={e:M>>i&1 for i,e in enumerate(pk)}
    out=[]
    ix={f:i for i,f in enumerate(fl)}
    for c in itertools.product((0,1),repeat=k):
        if any(c[x]==c[y] and E[x,y]!=1-c[x] for x,y in pk): continue
        v=np.zeros(len(fl))
        def e(cx,cy,b):
            q=(1. if cx==0 else 0.) if cx==cy else al
            return q if b else 1-q
        # sum over all labelled (nb tuple, inner edges) -> canonical flag
        for f,i in ix.items():
            nbs,inn=f; tot=0
            seen=set()
            for q in permutations(range(s)):
                pp=list(combinations(range(s),2)); IE={}
                for (a,b),x in zip(pp,inn): IE[a,b]=IE[b,a]=x
                g=(tuple(nbs[a] for a in q),tuple(IE[q[a],q[b]] for a,b in pp))
                if g in seen: continue
                seen.add(g)
                for cc in itertools.product((0,1),repeat=s):
                    p=1.
                    for a in range(s):
                        p*=be if cc[a]==0 else 1-be
                        for l in range(k): p*=e(cc[a],c[l],g[0][a]>>l&1)
                    for (a,b),x in zip(pp,g[1]): p*=e(cc[a],cc[b],x)
                    tot+=p
            v[i]=tot
        assert abs(v.sum()-1)<1e-9
        out.append((c,v))
    return out
def issplit(A):
    n=len(A)
    return any(all(A[x][y]==(1 if (S>>x&1) else 0) for x,y in combinations(range(n),2) if (S>>x&1)==(S>>y&1)) for S in range(1<<n))
if __name__=="__main__":
    print(al,be,lam)
    print('split',sum(issplit(A) for A in d['adjs']))
    for (k,M),fl in zip(d['types'],d['flags']):
        R=rooted(k,M,fl,(7-k)//2)
        if R: print(k,M,len(fl),len(R),np.linalg.matrix_rank(np.array([v for c,v in R])))
        else: print(k,M,len(fl),0)
