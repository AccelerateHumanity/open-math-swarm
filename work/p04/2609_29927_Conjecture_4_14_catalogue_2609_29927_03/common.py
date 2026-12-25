import itertools
def nested(d):
    out=[]
    def rec(rest,ch):
        out.append(list(ch))
        for k in range(2,len(rest)+1):
            for A in itertools.combinations(rest,k):
                r2=[e for e in rest if e not in A]
                for dr in range(1,k): rec(r2,ch+[(A,dr)])
    rec(list(range(1,d+1)),[]); return out
def rankfn(d,ch):
    """rank function on bitmasks (bit e-1 for element e)"""
    pc=[bin(x).count('1') for x in range(1<<d)]
    best=pc[:];F=0;r=0
    for A,dr in ch:
        for e in A:F|=1<<(e-1)
        r+=dr
        best=[min(b,r+pc[S&~F]) for S,b in enumerate(best)]
    return best
def maxmin(d):
    """light-to-heavy blocks"""
    for p in itertools.permutations(range(1,d+1)):
        bl=[[p[0]]]
        for x in p[1:]:
            if x>bl[-1][-1]: bl[-1].append(x)
            else: bl.append([x])
        yield tuple(map(tuple,bl))
def setcomps(els):
    els=list(els)
    if not els: yield (); return
    for k in range(1,len(els)+1):
        for A in itertools.combinations(els,k):
            rest=[e for e in els if e not in A]
            for r in setcomps(rest): yield (A,)+r
def mask(A): return sum(1<<(e-1) for e in A)
def generic(R,pi,T=0):
    for b in reversed(pi):
        U=T|mask(b)
        if sum(R[T|1<<(e-1)]-R[T] for e in b)!=R[U]-R[T]: return 0
        T=U
    return 1
