# closed segment C (length b, interior vertices visited once by C, labelled by colour missing at their visit on R)
# R: r edges coloured periodically 1,2,0,1,... f_1=1,f_r=r mod 3. all three ways of joining at w.
import itertools,sys
def cols(b):
    return itertools.product(range(3),repeat=b)
def x4(*c):  # excess for the visible edges
    return tuple(c.count(i)-len(c)//2 for i in range(3))
def ok(e,xu,xv): return all(xu[i]+xv[i]<= (1 if i==e else -1) for i in range(3))
def patterns(b,r):
    """list of dict s->set(allowed labels) , as product constraints are pairwise: return function list"""
def solve_sets(b,r):
    f1,fr=1,r%3; f2=2; fr1=(r-1)%3
    # vertex next to w on R along f1: visit (f1,f2); unknown rest -> worst excess 0 on both, third -1
    def worst(p): return tuple(0 if i in p else -1 for i in range(3))
    wa,wb=worst((f1,f2)),worst((fr1,fr))
    pats=set()
    for c in cols(b):
        xw=x4(f1,fr,c[0],c[-1])
        if max(xw)>0: continue
        if not(ok(f1,xw,wa) and ok(fr,xw,wb)): continue
        yield c,xw
def good_labels(b,r,N=False):
    labs=(0,1,2,'N') if N else (0,1,2)
    good=set()
    for c,xw in solve_sets(b,r):
        # transfer: enumerate labels consistent
        part=[((),xw)]
        for s in range(1,b):
            new=[]
            for l,xp in part:
                for t in labs:
                    if t=='N':
                        x=x4(c[s-1],c[s])
                    else:
                        o=[i for i in range(3) if i!=t]; x=x4(c[s-1],c[s],*o)
                        if max(x)>0: continue
                    if ok(c[s-1],xp,x): new.append((l+(t,),x))
            part=new
        for l,x in part:
            if ok(c[-1],x,xw): good.add(l)
    return good
if __name__=="__main__":
    for b in range(3,10):
        for r in range(3):
            if (b+r)%3==0: continue
            g=good_labels(b,r); bad=[l for l in itertools.product(range(3),repeat=b-1) if l not in g]
            print(b,'r',r,'m',(b+r)%3,len(bad),[''.join(map(str,l)) for l in bad][:40],flush=True)
