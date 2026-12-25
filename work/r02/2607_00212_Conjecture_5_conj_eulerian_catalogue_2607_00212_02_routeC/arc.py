# m=2 mod 3, min degree>=4. Minimal arc [0,D]: vertices 1..D-1 inside distinct, each with a partner outside.
# State: cyclic list of (vertex, gap to next) gap=(residue,exact1?). Moves: reverse the arc between two visits.
# win: labels F(fwd=0),B(fwd=2): FF, BB, F?B on exactly consecutive positions.
import itertools,sys
def win(L):
    n=len(L); pos={}; pre=[0]
    for v,(r,e) in L: pre.append(pre[-1]+r)
    for i,(v,_) in enumerate(L): pos.setdefault(v,[]).append(i)
    lab=[1]*n
    for v,(a,b) in pos.items():
        d=(pre[b]-pre[a])%3; lab[a]=d; lab[b]=(2-d)%3
    for i in range(n):
        j=(i+1)%n;k=(i+2)%n
        if L[i][1][1]:
            if lab[i]==lab[j]!=1: return True
            if L[j][1][1] and lab[i]==0 and lab[k]==2: return True
    return False
def rev(L,v):
    a,b=[i for i,x in enumerate(L) if x[0]==v]
    vs=[x[0] for x in L]; g=[x[1] for x in L]
    vs[a:b+1]=vs[a:b+1][::-1]; g[a:b]=g[a:b][::-1]
    return tuple(zip(vs,g))
def wins(L,depth):
    seen={L};fr=[L]
    if win(L): return 0
    for d in range(1,depth+1):
        nf=[]
        for x in fr:
            for v in {y[0] for y in x}:
                y=rev(x,v)
                if y not in seen:
                    if win(y): return d
                    seen.add(y);nf.append(y)
        fr=nf
    return None
if __name__=="__main__":
    for D in range(3,int(sys.argv[1])+1):
        cnt={};ex=None
        for f in itertools.product(range(3),repeat=D-1):
            # quick test via order-independent moves happens in wins; partner coordinate = j+f_j mod 3
            for perm in itertools.permutations(range(1,D)):
                co=[(j+f[j-1])%3 for j in perm]
                L=[(j,(1,1)) for j in range(D)]; prev=D%3; gaps=[]
                pts=[(0,D%3)]+[(j,c) for j,c in zip(perm,co)]
                for q in range(len(pts)):
                    nx=pts[q+1][1] if q+1<len(pts) else 2
                    L.append((pts[q][0],((nx-pts[q][1])%3,0)))
                r=wins(tuple(L),int(sys.argv[2])); cnt[r]=cnt.get(r,0)+1
                if r is None and ex is None: ex=(f,perm)
                if r in(0,): break
        print(D,cnt,ex,flush=True)
