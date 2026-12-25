"""Search explicit words. Layers: 0, +-1, +-2, +-9(face). rot as in the paper (right-hand rule)."""
import itertools,random,sys
from collections import deque
def mk(ls,maxs):
    lay=[0]+[s*l for l in maxs for s in(1,-1)]
    cells=[c for c in itertools.product(lay+[9,-9],repeat=3) if sum(abs(v)==9 for v in c)==1]
    ix={c:n for n,c in enumerate(cells)}
    def T(i,l):
        p=[]
        for c in cells:
            d=c
            if c[i]==l:
                x,y,z=c; d=[(x,-z,y),(z,y,-x),(-y,x,z)][i]
            p.append(ix[d])
        return tuple(p)
    return cells,ix,{(i,l):T(i,l) for i in range(3) for l in lay+[9,-9]}
mul=lambda p,q: tuple(p[a] for a in q)   # p after q
def inv(p):
    r=[0]*len(p)
    for a,b in enumerate(p): r[b]=a
    return tuple(r)
sup=lambda p:[a for a,b in enumerate(p) if a!=b]
def comm(p,q): return mul(mul(p,q),mul(inv(p),inv(q)))
def three(p):
    s=sup(p); return len(s)==3
def cyc(p):
    a=min(sup(p)); return (a,p[a],p[p[a]])
def words(T,lets,start,goalfix,maxn=10**7):
    "BFS on triples: word (list of letters, applied first to last) from start triple"
    seen={start:None};q=deque([start])
    while q:
        t=q.popleft()
        for l in lets:
            u=tuple(T[l][a] for a in t)
            if u not in seen: seen[u]=(t,l);q.append(u)
    def path(t):
        w=[]
        while seen[t]: t,l=seen[t]; w.append(l)
        return w[::-1]
    return seen,path
kind=lambda c:(''.join(sorted('F' if abs(v)==9 else str(abs(v)) for v in c)))
def main2():
    print("== model 2")
    cells,ix,T=mk(2,[1,2])
    A=[(i,s) for i in range(3) for s in(1,-1)];B=[(i,2*s) for i in range(3) for s in(1,-1)];F=[(i,9*s) for i in range(3) for s in(1,-1)]
    D={}
    for a in A:
        for b in B:
            r=comm(T[a],T[b]); 
            if len(sup(r))==6: D[(a,b)]=r
    C1=set();st=[ix[(1,2,9)]]
    while st:
        c=st.pop()
        if c in C1: continue
        C1.add(c); st+= [p[c] for p in T.values()]
    # K elements: D conjugated by <=1 slice; faces t
    K={}
    for k,r in D.items():
        K.setdefault(r,((),k))
        for z in A+B: K.setdefault(mul(mul(T[z],r),inv(T[z])),((z,),k))
    print("K sample",len(K))
    best={}
    for f in F:
        for r,w in K.items():
            q=mul(mul(T[f],r),inv(T[f]))
            for r2,w2 in K.items():
                x=comm(r2,q)
                if len(sup(x))==3:
                    k='C1' if sup(x)[0] in C1 else 'C2'; n=len(w[0])+len(w2[0])
                    if k not in best or best[k][0]>n: best[k]=(n,f,w,w2,[cells[a] for a in cyc(x)])
    print(best)
    r=D[((0,1),(1,2))]; print("base D",[ (cells[a],cells[r[a]]) for a in sup(r)])
    s1=[a for a in sup(r) if a in C1]; a0=s1[0]; st=(a0,r[a0],r[r[a0]])
    seen,path=words(T,A+B,st,2)
    ws=[path((st[0],st[1],x)) for x in C1 if x not in st[:2]]
    print("triples",len(seen),max(map(len,ws)))

if __name__=="__main__":
    if "2" in sys.argv: main2(); sys.exit()
    print("== model 1")
    cells,ix,T=mk(1,[1])
    B=[(i,s) for i in range(3) for s in(1,-1)]; Z=[k for k in T]
    conj=[((),b,T[b]) for b in B]+[((z,),b,mul(mul(T[z],T[b]),inv(T[z]))) for z in Z for b in B]+[((z,y),b,mul(mul(T[z],mul(mul(T[y],T[b]),inv(T[y]))),inv(T[z]))) for z in Z for y in Z for b in B]
    found={}
    for h,b,p in conj:
        for h2,b2,q in conj:
            r=comm(p,q)
            if len(sup(r))==3:
                k=kind(cells[sup(r)[0]])
                n=len(h)+len(h2)
                if k not in found or found[k][0]>n: found[k]=(n,h,b,h2,b2,[cells[a] for a in cyc(r)])
    for k,v in found.items():
        print(k,v)
        st=tuple(ix[c] for c in v[5]); seen,path=words(T,Z,st,2)
        ws=[path((st[0],st[1],x)) if (st[0],st[1],x) in seen else None for x in range(len(cells)) if kind(cells[x])==k and x not in st[:2]]
        print(" triples",len(seen),"maxlen",max(len(w) if w is not None else 99 for w in ws))
    main2()
