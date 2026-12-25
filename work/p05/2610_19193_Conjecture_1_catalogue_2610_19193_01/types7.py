# Enumerate all segment-types of dissections into N rectangles: tilings of a WxH grid, W+H=N+1,
# in which every interior grid line carries a side (then each line carries exactly one segment, no crosses).
import sys
def tilings(W,H,N):
    full=(1<<(W*H))-1; out=[]; R=[]
    def rec(occ):
        if occ==full:
            if len(R)==N:
                xs={r[0] for r in R}; ys={r[1] for r in R}
                if len(xs)==W and len(ys)==H: out.append(tuple(R))
            return
        if len(R)==N: return
        p=0
        while occ>>p&1: p+=1
        y,x=divmod(p,W)
        for w in range(1,W-x+1):
            if occ>>(p+w-1)&1: break
            row=((1<<w)-1)<<p; m=0
            for h in range(1,H-y+1):
                m|=row<<(W*(h-1))
                R.append((x,y,x+w,y+h)); rec(occ|m); R.pop()
    rec(0); return out
def canon(T,W,H):
    # canonical labelled type: relabel interior v/h segments by order of first use along a canonical traversal;
    # traversal = topological order of 'below-left' relation refined by segment adjacency
    # use brute: iterative peeling from the corner (0,0)
    n=len(T); left=list(range(n)); order=[]
    # "NW-peel" order: i<j if i left-of/below j through shared segments; pick unique minimal via diag order
    pre=lambda i,j:(T[i][2]==T[j][0]) or (T[i][3]==T[j][1])
    while left:
        s=[j for j in left if not any(pre(i,j) for i in left if i!=j)]
        s.sort(key=lambda j:(T[j][1],T[j][0])); order.append(s[0]); left.remove(s[0])
    ids={}; k=[]
    for j in order:
        r=[]
        for a,(t,v) in enumerate((('v',T[j][0]),('h',T[j][1]),('v',T[j][2]),('h',T[j][3]))):
            M=W if t=='v' else H
            r.append(0 if v==0 else -1 if v==M else ids.setdefault((t,v),len(ids)+1))
        k.append(tuple(r))
    return tuple(k)
def two(T):  # two rectangles sharing a full common side
    for a in T:
        for b in T:
            if a[2]==b[0] and a[1]==b[1] and a[3]==b[3]: return True
            if a[3]==b[1] and a[0]==b[0] and a[2]==b[2]: return True
    return False
if __name__=="__main__":
    for N in range(2,9 if len(sys.argv)<2 else int(sys.argv[1])+1):
        tot=0; cl={}; sv={}
        for W in range(1,N+1):
            for T in tilings(W,N+1-W,N):
                tot+=1; k=canon(T,W,N+1-W); cl[k]=1
                if not two(T): sv.setdefault(k,(W,N+1-W,T))
        print(N,'grid tilings',tot,'classes<=',len(cl),'survive full-side test',len(sv),flush=True)
        if N==7:
            for k,v in sv.items(): print(v)
