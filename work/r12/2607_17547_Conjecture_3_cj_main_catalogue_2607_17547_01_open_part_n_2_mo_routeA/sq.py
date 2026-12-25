# family L_n : gadgets P,Q + swapped row pairs, all relative to the table of Z_n
def dP(a,b):            # rows 0..3 (b = column relative to gadget)
    o=b%2==1
    if a==0: return 3 if b in(1,5,8) else 1 if b==4 else 2 if o and b>10 else 0
    if a==1: return 1 if b in(1,2,3,6) else 2 if b in(4,7,9) or (o and b>10) else 0
    if a==2: return 1 if b==3 else -1 if b in(2,6,9) else -2 if b in(4,8) or (o and b!=7) else 0
    if a==3: return -1 if b in(4,5,8,9) else -2 if o else 0
def dQ(a,b,z):          # rows 0..2, special column z odd
    o=b%2==1
    if a==0: return 1 if b in(z,z+1) else 2 if o else 0
    if a==1: return 1 if b==z else -1 if b==z+1 else 0
    if a==2: return -2 if o else 0
def params(n):
    """returns list of gadgets (kind,row0,param), bulk start, number of blocks"""
    if n%4==0: return [('P',0,0),('P',4,4),('Q',8,13)],11,(n-28)//4
    return [('P',0,0),('Q',4,5),('Q',7,7)],10,(n-22)//4
def delta(n,r,c,g=None):
    gs,R,j=params(n)
    if r>=R:
        i=r-R
        if i>=4*j: return 0
        o=c%2
        return 2*o if i%4==0 else -2*o if i%4==2 else 0
    for k,r0,z in reversed(gs):
        if r>=r0:
            return dP(r-r0,(c-z)%n) if k=='P' else dQ(r-r0,c,z)
def square(n): return [[(r+c+delta(n,r,c))%n for c in range(n)] for r in range(n)]
def latin(L):
    n=len(L);S=set(range(n))
    return all(set(x)==S for x in L) and all(set(x)==S for x in zip(*L))
if __name__=="__main__":
    for n in range(28,72,2):
        L=square(n); D=[[delta(n,r,c) for c in range(n)] for r in range(n)]
        mx=[max(x) for x in D]; 
        print(n,latin(L),sum(mx)-n//2,sum(min(x) for x in D)+n//2,[(r,x.index(max(x))) for r,x in enumerate(D) if x.count(max(x))==1])
