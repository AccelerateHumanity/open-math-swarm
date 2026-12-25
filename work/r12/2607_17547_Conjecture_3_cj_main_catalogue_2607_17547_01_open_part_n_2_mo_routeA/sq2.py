from sq import dP,dQ,latin
# layout: gadgets, j0 fixed blocks, then g free rows, then (n-n0)/4 growing blocks starting at row R, then free rows
RR={0:11,2:18}   # overwritten by scans
def head(n):
    if n%4==0: return [('P',0,0),('P',4,4),('Q',8,13)],11,0,28
    return [('P',0,0),('Q',4,5),('Q',7,7)],10,2,30
def blk(i,c):
    o=c%2
    return 2*o if i%4==0 else -2*o if i%4==2 else 0
def delta(n,r,c):
    gs,H,j0,n0=head(n); R=RR[n%4]
    if r<H:
        for k,r0,z in reversed(gs):
            if r>=r0: return dP(r-r0,(c-z)%n) if k=='P' else dQ(r-r0,c,z)
    if r<H+4*j0: return blk(r-H,c)
    if R<=r<R+(n-n0): return blk(r-R,c)
    return 0
def square(n): return [[(r+c+delta(n,r,c))%n for c in range(n)] for r in range(n)]
