# which label words are solvable when defects of C are confined to positions 0..K and b-K2..b (C open: one tour) or closed circuit
import itertools
from cyc import *
def steps_ok(c,b,K,K2):
    # interior steps constant sign (+ or -) and equal on the middle block K..b-K2
    st=[(c[s]-c[s-1])%3 for s in range(1,b)]  # st[s-1] step at interior s
    mid=[st[s-1] for s in range(K+1,b-K2)]
    return len(set(mid))<=1 and 0 not in mid
def good2(b,r,K,K2,N):
    labs=(0,1,2,'N') if N else (0,1,2); good=set(); full=0
    for c,xw in solve_sets(b,r):
        if not steps_ok(c,b,K,K2): continue
        part=[((),xw)]
        for s in range(1,b):
            new=[]
            for l,xp in part:
                for t in labs:
                    if t=='N':
                        if 'N' in l: continue
                        x=x4(c[s-1],c[s])
                        if max(x)>0: continue
                    else:
                        x=x4(c[s-1],c[s],*[i for i in range(3) if i!=t])
                        if max(x)>0: continue
                    if ok(c[s-1],xp,x): new.append((l+(t,),x))
            part=new
        for l,x in part:
            if ok(c[-1],x,xw): good.add(l)
    return good
def allw(b,N):
    return [l for l in itertools.product((0,1,2,'N') if N else (0,1,2),repeat=b-1) if l.count('N')<=1]
if __name__=="__main__":
    for N in (False,True):
        for b in range(2,9):
            for r in range(3):
                if (b+r)%3==0: continue
                if N and (b+r)%3==2: continue
                out=[]
                for K,K2 in ((0,0),(1,0),(1,1),(2,0),(2,1),(2,2),(3,2),(99,0)):
                    g=good2(b,r,K,K2,N); bad=[l for l in allw(b,N) if l not in g]
                    out.append(((K,K2),len(bad)))
                    if not bad: break
                print('N' if N else '-','b',b,'r',r,'m',(b+r)%3,out,[''.join(map(str,l)) for l in bad][:12],flush=True)
