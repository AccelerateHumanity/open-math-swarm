"""The proof run as an algorithm.  Input: n-regular red graph on 2n+1 vertices, x != y.
Start from a cover (alternating x-y path + alternating cycles) and apply ONLY the surgeries used in
the write-up.  Every surgery is validated.  The proof says: while a cycle is left, some surgery applies.
Usage: proof_algorithm.py seconds seed"""
import sys, random, time, itertools
from collections import Counter
import networkx as nx
stat=Counter()
class Cover: pass
def valid_path(c,p,s,vs):
    # c[u][v] True=red ; alternating starting with colour s
    if len(p)!=len(vs) or set(p)!=set(vs): return False
    return all(c[p[i]][p[i+1]]==(s if i%2==0 else not s) for i in range(len(p)-1))
def valid_cycle(c,C):
    k=len(C); return k%2==0 and len(set(C))==k and all(c[C[i]][C[(i+1)%k]]==(i%2==0) for i in range(k))
def norm_cycle(c,C):
    return C if c[C[0]][C[1]] else C[1:]+C[:1]
def view(c,P,s):
    """colours swapped if s is blue so that the path starts red"""
    return (lambda u,v:c[u][v]) if s else (lambda u,v:not c[u][v])
def cyc(red,C):
    if not red(C[0],C[1]): C=C[1:]+C[:1]
    k=len(C); rho={};beta={}
    for i in range(k):
        j=(i+1)%k
        if i%2==0: rho[C[i]]=C[j]; rho[C[j]]=C[i]
        else: beta[C[i]]=C[j]; beta[C[j]]=C[i]
    return C,rho,beta,C[0::2],C[1::2]
def walk(st,first,second,k):
    r=[st]
    for i in range(k-1): r.append((first if i%2==0 else second)[r[-1]])
    return r
def full(st,skip,oth,k):  # hamilton path of C starting at st, C minus the edge st-skip[st]
    return walk(st,oth,skip,k)
def chordpath(C,u,v,skip,oth): # C - u skip(u) - v skip(v) + uv, same class, ends skip(u)..skip(v)
    k=len(C)
    a=[u]                        # go from u by oth away from skip(u) until skip(v)
    t=0
    while a[-1]!=skip[v]: a.append((oth if t%2==0 else skip)[a[-1]]); t+=1
    b=[v]; t=0
    while b[-1]!=skip[u]: b.append((oth if t%2==0 else skip)[b[-1]]); t+=1
    # path: skip(u) .. v , u .. skip(v)
    return b[::-1]+a
def lemma_SR(red,P,C,rho,beta,cls):
    x,y=P[0],P[-1];p1,pl=P[1],P[-2];k=len(C)
    for K in cls:
        U=[u for u in K if not red(x,u) and not red(pl,beta[u])]
        V=[v for v in K if red(p1,v) and red(y,rho[v])]
        if U and V:
            u,v=random.choice(U),random.choice(V)
            a=[u];t=0
            while a[-1]!=v or t%2: a.append((rho if t%2==0 else beta)[a[-1]]);t+=1
            b=[beta[u]];t=0
            while b[-1]!=rho[v] or t%2: b.append((rho if t%2==0 else beta)[b[-1]]);t+=1
            return [x]+a+P[1:-1]+b+[y]
def one_cycle(red,P,C):
    """surgeries with one cycle; returns (new path, starts_red_in_view)"""
    C,rho,beta,A,B=cyc(red,C); k=len(C); L=len(P); m=k//2
    # insertion of the whole cycle in an edge
    for j in range(L-1):
        col=(j%2==0); sk=rho if col else beta; ot=beta if col else rho
        for u in C:
            if red(P[j],u)==col and red(P[j+1],sk[u])==col:
                return 'ins',P[:j+1]+full(u,sk,ot,k)+P[j+1:],True
    # Lemma 3 : two arcs in the edges j, j+2
    for j in range(L-3):
        col=(j%2==0); sk=rho if col else beta; ot=beta if col else rho
        for u in C:
            if red(P[j],u)!=col: continue
            W=full(u,sk,ot,k)
            for e in range(2,k,2):
                if red(P[j+1],W[e-1])==col and red(P[j+2],W[e])==col and red(P[j+3],W[-1])==col:
                    return 'two',P[:j+1]+W[:e]+P[j+1:j+3]+W[e:]+P[j+3:],True
    q=lemma_SR(red,P,C,rho,beta,(A,B))
    if q: return 'SR',q,False
    # same-class chords, inserted in one edge or used with a chord of the path
    for sk,ot,col in ((beta,rho,False),(rho,beta,True)):
        for K in (A,B):
            for u,v in itertools.permutations(K,2):
                if red(u,v)!=col: continue
                D=chordpath(C,u,v,sk,ot)
                for j in range(0 if col else 1,L-1,2):
                    if red(P[j],D[0])==col and red(P[j+1],D[-1])==col:
                        return 'chord-ins',P[:j+1]+D+P[j+1:],True
                r=path_chord(red,P,D,col)
                if r: return 'chord-chord',r,True
        for u in C:
            r=path_chord(red,P,full(u,sk,ot,k),col)
            if r: return 'pathchord',r,True
def path_chord(red,P,D,col):
    L=len(P)
    # p_i p_j colour col, same parity, i-1 -> D -> j-1, reversed to i, chord to j
    for i in range(1 if col else 2,L,2):
        if red(P[i-1],D[0])!=col: continue
        for j in range(i+2,L,2):
            if red(P[i],P[j])==col and red(P[j-1],D[-1])==col:
                return P[:i]+D+P[i:j][::-1]+P[j:]
    for i in range(0 if col else 1,L,2):   # mirror image
        for j in range(i+2,L-1,2):
            if red(P[i],P[j])==col and red(P[i+1],D[0])==col and red(P[j+1],D[-1])==col:
                return P[:i+1]+P[i+1:j+1][::-1]+D+P[j+1:]
def two_cycles(red,C1,C2):
    """domination, or a merged cycle"""
    C1,r1,b1,A1,B1=cyc(red,C1);C2,r2,b2,A2,B2=cyc(red,C2)
    if len(C1)<len(C2): return two_cycles(red,C2,C1)
    for s1,o1,s2,o2,col in((r1,b1,r2,b2,True),(b1,r1,b2,r2,False)):
        for u in C1:
            for w in C2:
                if red(u,w)==col and red(s1[u],s2[w])==col:
                    return 'cc',full(s1[u],s1,o1,len(C1))+full(w,s2,o2,len(C2))
    # tracks: insert C2 pairwise
    for O1 in(C1,C1[::-1]):
        for O2 in (C2,C2[::-1]):
            a,b=len(O1),len(O2)
            for i in range(a):
                for j in range(b):
                    ok=True;ins={}
                    for l in range(b//2):
                        i0=(i-2*l)%a; p,q=O1[i0],O1[(i0+1)%a]; s,t=O2[(j+2*l)%b],O2[(j+2*l+1)%b]
                        cl=red(p,q)
                        if red(s,t)==cl or red(p,s)!=cl or red(t,q)!=cl: ok=False;break
                        ins[i0]=[s,t]
                    if ok:
                        out=[]
                        for z in range(a): out.append(O1[z]); out+=ins.get(z,[])
                        return 'cc-pairs',out
def dom(red,C1,C2):
    _,_,_,A1,B1=cyc(red,C1)
    for K,Kp in((A1,B1),(B1,A1)):
        if all(red(a,c) for a in K for c in C2) and all(not red(b,c) for b in Kp for c in C2): return K,Kp
def chain(red,P,C1,C2):
    """p_j -> C1 -> C2 -> p_{j+1}"""
    for Ca,Cb in((C1,C2),(C2,C1)):
        _,ra,ba,_,_=cyc(red,Ca);_,rb,bb,_,_=cyc(red,Cb)
        for j in range(len(P)-1):
            col=j%2==0; sa,oa,sb,ob=(ra,ba,rb,bb) if col else (ba,ra,bb,rb)
            for u in Ca:
                if red(P[j],u)!=col: continue
                for w in Cb:
                    if red(sa[u],w)==col and red(sb[w],P[j+1])==col:
                        return 'chain',P[:j+1]+full(u,sa,oa,len(Ca))+full(w,sb,ob,len(Cb))+P[j+1:],True
        # Lemma on I+ / I-  (U = Cb - w, W = Ca + w) and its mirror image
        x,y=P[0],P[-1]
        for PP,rd,swap in((P,red,False),(P[::-1],lambda u,v:not red(u,v),True)):
            _,r1,b1,A1,B1=cyc(rd,Ca);_,r2,b2,_,_=cyc(rd,Cb)
            d=dom(rd,Ca,Cb)
            if not d: continue
            K=d[0]
            for w in Cb:
                if rd(PP[0],b2[w]) or not rd(PP[1],r2[w]): continue
                for u in K:
                    if rd(PP[-2],u): continue
                    for v in K:
                        if not rd(PP[-1],r1[v]): continue
                        U=[b2[w]];t=0
                        while U[-1]!=r2[w] or t%2: U.append((r2 if t%2==0 else b2)[U[-1]]);t+=1
                        a=[u];t=0
                        while a[-1]!=v or t%2: a.append((r1 if t%2==0 else b1)[a[-1]]);t+=1
                        b=[b1[u]];t=0
                        while b[-1]!=r1[v] or t%2: b.append((r1 if t%2==0 else b1)[b[-1]]);t+=1
                        N=[PP[0]]+U+PP[1:-1]+a+[w]+b+[PP[-1]]
                        return 'I+I-',(N[::-1] if swap else N),False
def cycle_chord_cycle(red,C1,C2):
    for D1,D2 in((C1,C2),(C2,C1)):
        D1,r,b,A,B=cyc(red,D1);D2,r2,b2,_,_=cyc(red,D2)
        for sk,ot,s2,o2,col in((b,r,b2,r2,False),(r,b,r2,b2,True)):
            for K in(A,B):
                for u,v in itertools.combinations(K,2):
                    if red(u,v)==col:
                        D=chordpath(D1,u,v,sk,ot)
                        for w in D2:
                            if red(D[-1],w)==col and red(s2[w],D[0])==col:
                                return 'cc-chord',D+full(w,s2,o2,len(D2))
def step(c,P,s,Cs):
    red=view(c,P,s)
    order=list(range(len(Cs))); random.shuffle(order)
    for i,j in itertools.combinations(order,2):
        z=two_cycles(red,Cs[i],Cs[j]) or cycle_chord_cycle(red,Cs[i],Cs[j])
        if z:
            stat[z[0]]+=1; return P,s,[Cs[l] for l in range(len(Cs)) if l not in(i,j)]+[z[1]]
        assert dom(red,Cs[i],Cs[j]) or dom(red,Cs[j],Cs[i]),"domination lemma"
    for i in order:
        z=one_cycle(red,P,Cs[i])
        if z:
            stat[z[0]]+=1; return z[1],(s if z[2] else not s),[Cs[l] for l in range(len(Cs)) if l!=i]
    for i,j in itertools.combinations(order,2):
        z=chain(red,P,Cs[i],Cs[j])
        if z:
            stat[z[0]]+=1; return z[1],(s if z[2] else not s),[Cs[l] for l in range(len(Cs)) if l not in(i,j)]
    return None
def cover(c,N,x,y,s):
    def mat(col,miss):
        G=nx.Graph(); G.add_nodes_from(v for v in range(N) if v!=miss)
        E=[(u,v) for u in range(N) for v in range(u) if u!=miss and v!=miss and c[u][v]==col]; random.shuffle(E)
        G.add_edges_from((u,v,{'weight':random.random()}) for u,v in E)
        M=nx.max_weight_matching(G,maxcardinality=True); assert 2*len(M)==N-1,"near-perfect matching"
        d={}
        for u,v in M: d[u]=v;d[v]=u
        return d
    R,B=mat(s,y),mat(not s,x)
    P=[x];t=0
    while P[-1]!=y or t%2: P.append((R if t%2==0 else B)[P[-1]]);t+=1
    seen=set(P);Cs=[]
    for v in range(N):
        if v not in seen:
            C=[v];t=0
            while True:
                w=(R if t%2==0 else B)[C[-1]];t+=1
                if w==v: break
                C.append(w)
            seen|=set(C);Cs.append(C)
    return P,Cs
def regular(n):
    N=2*n+1;kind=random.random()
    if kind<.3: return nx.to_numpy_array(nx.random_regular_graph(n,N))>0
    # structured start: weighted random regular graph (b-matching by greedy + switches towards a pattern)
    G=nx.random_regular_graph(n,N); a=(nx.to_numpy_array(G)>0)
    t=random.choice([2,2,3,4]); part=[random.randrange(t) for _ in range(N)]
    pat=[[random.random()<.5 for _ in range(t)] for _ in range(t)]
    for i in range(t):
        for j in range(i): pat[i][j]=pat[j][i]
    want=lambda u,v:pat[part[u]][part[v]]
    for _ in range(random.choice([200,2000,6000])):
        p,q,r,s=random.sample(range(N),4)
        if a[p][q] and a[r][s] and not a[p][r] and not a[q][s]:
            g=want(p,r)+want(q,s)-want(p,q)-want(r,s)
            if g>=0:
                for u,v,z in((p,q,0),(r,s,0),(p,r,1),(q,s,1)): a[u][v]=a[v][u]=bool(z)
    return a
if __name__=='__main__':
    T=float(sys.argv[1]);random.seed(int(sys.argv[2]));t0=time.time();runs=0
    while time.time()-t0<T:
        n=random.choice([4,4,6,6,8,8,10]);N=2*n+1;a=regular(n);c=[[bool(v) for v in r] for r in a]
        assert all(sum(r)==n for r in c)
        for _ in range(4):
            x,y=random.sample(range(N),2);s=random.random()<.5
            P,Cs=cover(c,N,x,y,s);stat['start cycles %d'%len(Cs)]+=1
            while Cs:
                z=step(c,P,s,Cs)
                if z is None: print("STUCK",n,x,y,s,P,Cs,[[int(v) for v in r] for r in c]);sys.exit(1)
                P,s,Cs2=z; assert len(Cs2)<len(Cs); Cs=Cs2
                rest=[v for C in Cs for v in C]
                assert len(set(P)|set(rest))==N==len(P)+len(rest) and valid_path(c,P,s,P) and P[0]==x and P[-1]==y
                for C in Cs: assert valid_cycle(c,norm_cycle(c,C))
            runs+=1
    print("runs",runs,dict(stat))
