# literal transcription of the definitions in draft.lean; prints the minimal gap and the bidegrees where it occurs
import itertools, numpy as np
def linked(S,u,v,n): return all(e in S for e in range(min(u,v),max(u,v)))
for n in range(1,6):
    st=[(frozenset(S),l) for k in range(n+1) for S in itertools.combinations(range(n),k) for l in itertools.product((0,1),repeat=n+1)
        if all(l[u]==l[v] for u in range(n+1) for v in range(n+1) if linked(S,u,v,n))]
    ix={s:i for i,s in enumerate(st)}; D=np.zeros((len(st),)*2)
    for x in st:
        for e in range(n):
            if e in x[0] or (x[1][e] and x[1][e+1]): continue
            S=x[0]|{e}; lab=x[1][e]|x[1][e+1]
            l=tuple(lab if linked(S,v,e,n) else x[1][v] for v in range(n+1))
            D[ix[(S,l)],ix[x]]+=(-1)**sum(1 for f in x[0] if f<e)
    assert abs(D@D).max()<1e-12
    L=D.T@D+D@D.T
    def deg(x):
        c=[v for v in range(n+1) if all(v<=u for u in range(n+1) if linked(x[0],u,v,n))]
        return len(x[0]),sum(1-2*x[1][v] for v in c)+len(x[0])
    d=[deg(x) for x in st]; mins={}
    for b in set(d):
        I=[i for i in range(len(st)) if d[i]==b]; e=[t for t in np.linalg.eigvalsh(L[np.ix_(I,I)]) if t>1e-8]
        if e: mins[b]=e[0]
    m=min(mins.values()); print(n,len(st),round(m,6),round(2-2*np.cos(np.pi/(n+2)),6),"at",sorted(b for b in mins if mins[b]<m+1e-9),"expected",(0,3-n))
