from trans import *
import collections
for n0 in(28,30):
    ct=collections.Counter()
    for p1 in range(0,n0+1):
        for p2 in range(p1,n0+1):
            for a in(0,1):
                al=cells(n0,p1,p2,a)
                if al is None: ct['none']+=1;continue
                rows=collections.Counter(r for r,c in al)
                ct['ok',len(rows)==n0,len({c for r,c in al})==n0,len({s for d,s in al.values()})==n0]+=1
                if (p1,p2)==(12,20): print(a,len(al),[rows[r] for r in range(n0)])
    print(n0,ct)
    # base m=0 only
    import trans
    trans.cells=lambda n0,p1,p2,a:{(r,c):(delta(n0,0,r,c),(r+c+delta(n0,0,r,c))%n0) for r in range(n0) for c in range(n0)}
    print([solve(n0,0,0,0,i,60) for i in range(3)]); trans.cells=cells
