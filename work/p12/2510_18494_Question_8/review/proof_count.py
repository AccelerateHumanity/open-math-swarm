"""Independent recount for the PROOF review. Enumerates ALL partitions satisfying the FAT equations
(no bound on the number of classes, no lemma from the proof), exact integers. A branch is cut only when
two vertices whose neighbours are all coloured already contradict 'one alpha, one beta' (later classes
cannot repair that). Then irreducible = no other FAT partition refines it; compared with the list P_i."""
import sys
from fractions import Fraction as F
def G(n):
    V=['c','d']+[('y',i) for i in range(n+2)]+[(t,j) for j in range(n) for t in 'uvpq']
    ix={v:i for i,v in enumerate(V)}; E=[]
    for i in range(n+2): E+=[('c',('y',i)),('d',('y',i))]
    for j in range(n): E+=[('c',('u',j)),(('u',j),('v',j)),(('v',j),'d'),('c',('p',j)),('c',('q',j)),(('p',j),('q',j))]
    return V,[(ix[a],ix[b]) for a,b in E]
def fats(N,E):
    A=[[] for _ in range(N)]
    for a,b in E: A[a].append(b);A[b].append(a)
    seen={0};st=[0]
    while st:
        for y in A[st.pop()]:
            if y not in seen: seen.add(y);st.append(y)
    assert len(seen)==N, 'disconnected'
    ready=[[] for _ in range(N)]
    for v in range(N): ready[max([v]+A[v])].append(v)
    col=[-1]*N; out=[]
    def ok(vs,k,al,be):
        for v in vs:
            cnt=[0]*k
            for w in A[v]: cnt[col[w]]+=1
            for i in range(k):
                x=F(cnt[i],len(A[v]))
                if i==col[v]:
                    if be is None: be=x
                    elif be!=x: return None
                else:
                    if al is None: al=x
                    elif al!=x: return None
        return al,be
    def rec(i,k,al,be):
        if i==N:
            r=ok(range(N),k,None,None)
            if r:
                if r[0] is not None: assert 0<=r[0]<=1 and r[1]==1-(k-1)*r[0]
                out.append((tuple(col),k,r))
            return
        for c in range(k+1):
            col[i]=c; k2=max(k,c+1); r=ok(ready[i],k2,al,be)
            if r: rec(i+1,k2,*r)
        col[i]=-1
    rec(0,0,None,None); return out
def ref(p,q):
    m={}; return all(m.setdefault(a,b)==b for a,b in zip(p,q))
def irr(o): return [x for x in o if not any(y[0]!=x[0] and ref(y[0],x[0]) for y in o)]
def canon(l):
    m={}; return tuple(m.setdefault(a,len(m)) for a in l)
print('K2',len(irr(fats(2,[(0,1)])))); print('C6',len(irr(fats(6,[(i,(i+1)%6) for i in range(6)]))))
for n in range(1,int(sys.argv[1])+1):
    V,E=G(n); o=fats(len(V),E); I=irr(o)
    P={canon([(v=='c' or v[0]=='u' or (v[0]=='y' and v[1]!=i)) for v in V]) for i in range(n+2)}
    print('b',n+2,'vertices',len(V),'FAT',len(o),'irreducible',len(I),'equal to {P_i}:',{x[0] for x in I}==P,'(alpha,beta)',{tuple(map(str,x[2])) for x in I},flush=True)
