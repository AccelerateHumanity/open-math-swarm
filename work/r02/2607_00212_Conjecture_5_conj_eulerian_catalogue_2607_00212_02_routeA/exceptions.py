"""Clears the finite list of rejected words. Data: cycle C=w_0..w_{b-1}, R visits (one per vertex) in cyclic order `order`, gaps mod 3.
Step 1: re-root at another vertex of C. Step 2: explicit colouring with an own direction on each R-arc (exact check at C vertices,
worst case at every other vertex; a gap ==1 is tested both as a single edge and as a longer arc)."""
import itertools,sys
from rej import rejects
import automaton as a
ex,edge,worst=a.ex,a.edge,a.worst
REJ={rho:{b:set(w) for b,w in rejects(rho,17).items()} for rho in range(3)}
def words(b,rho,order,t):
    # t[v]= position mod 3 of v's visit; order = cyclic order of visits starting at 0
    pos={v:i for i,v in enumerate(order)}
    for v in range(b):
        yield v,''.join(str((t[u]-t[v]+(rho if pos[u]<pos[v] else 0)+2)%3) for u in [(v+i)%b for i in range(1,b)])
CS={}; ZC=0
def cyc(b):
    if b not in CS: CS[b]=list(itertools.product(range(3),repeat=b))
    return CS[b]
def arcs(b,order,g,single):
    """g[k] gap residue between order[k], order[k+1]; single[k]: arc is one edge. returns ((A,e)...,c) or None"""
    n=b; idx={v:k for k,v in enumerate(order)}
    CP=[c for c in cyc(b) if sum(c[i]==c[i-1] for i in range(b))<=ZC]
    opts=[[(A,1) for A in range(3)] if single[k] else [(A,e) for A in range(3) for e in(1,-1)] for k in range(n)]
    def END(k,s): return (s[0]+s[1]*(g[k]-1))%3
    for c in CP:
        # choose arcs along the R order: DFS with checks
        def rec(k,st,X):
            if k==n:
                x0=ex(END(n-1,st[-1]),st[0][0],c[-1 if order[0]==0 else order[0]-1],c[order[0]])
                if max(x0)>0: return None
                X=[x0]+X
                for j in (0,n-1):
                    if not arcok(j,st,X): return None
                pos={order[j]:X[j] for j in range(n)}
                return tuple(st) if all(edge(c[v],pos[v],pos[(v+1)%n]) for v in range(n)) else None
            for s in opts[k]:
                v=order[k]; x=ex(END(k-1,st[-1]),s[0],c[v-1],c[v])
                if max(x)>0: continue
                st.append(s);X.append(x)
                if k<2 or arcok(k-1,st,[None]+X):
                    r=rec(k+1,st,X)
                    if r: return r
                st.pop();X.pop()
            return None
        def arcok(j,st,X):
            A,e=st[j];B=END(j,st[j]);x,y=X[j],X[(j+1)%n]
            if single[j]: return edge(A,x,y)
            return edge(A,x,worst(A,(A+e)%3)) and edge(B,y,worst(B,(B-e)%3))
        for s in opts[0]:
            r=rec(1,[s],[])
            if r: return r,c
    return None
def main():
    for rho in range(3):
        for b,ws in REJ[rho].items():
            if not ws: continue
            left={}
            if b<=7:
                for w in ws:
                    t=[0]+[(int(x)+1)%3 for x in w]
                    for o in itertools.permutations(range(1,b)):
                        o=(0,)+o
                        if all(x in REJ[rho][b] for v,x in words(b,rho,o,t)):
                            g=tuple(((t[o[k+1]] if k+1<b else rho)-t[o[k]])%3 for k in range(b)); left[(o,g)]=1
            else:   # b=10: re-root at w_1; labels computed without knowing the order
                for w in ws:
                    t=[0]+[(int(x)+1)%3 for x in w]
                    ch=[{(t[u]-t[1]+s+2)%3 for s in (0,rho)} for u in range(2,b)]+[{(0-t[1]+rho+2)%3}]
                    assert not any(all(int(x[i]) in ch[i] for i in range(b-1)) for x in ws)
            # reduce by dihedral symmetry of C, rotation of R
            reps={}
            for o,g in left:
                best=None
                for r in range(b):
                    for q in range(b):
                        for s in (1,-1):
                            oo=tuple((s*o[(k+q)%b]+r)%b for k in range(b)); gg=tuple(g[(k+q)%b] for k in range(b)); 
                            if oo[0]==0 and (best is None or (oo,gg)<best): best=(oo,gg)
                reps[best]=1
            bad=[];n=0
            for o,g in reps:
                ones=[k for k in range(b) if g[k]==1]
                for sub in itertools.product((0,1),repeat=len(ones)):
                    single=[0]*b
                    for k,z in zip(ones,sub): single[k]=z
                    if any(single[k] and (o[k]-o[(k+1)%b])%b in (1,b-1) for k in range(b)): continue # would be a parallel edge
                    n+=1; r=arcs(b,o,g,single)
                    if r is None: bad.append((o,g,single))
            print('rho',rho,'b',b,'m',(b+rho)%3,'words',len(ws),'orders left after re-rooting',len(left),'up to symmetry',len(reps),'cases',n,'UNSOLVED',len(bad),bad[:6],flush=True)
if __name__=="__main__": main()
