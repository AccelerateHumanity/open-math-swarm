# Conjecture 1 (prime case), checked directly from the paper's definitions.
# Word = n-bit int, x_1 most significant. rk = prefix-parity integer.
def rk(x,n):
    r=p=0
    for i in range(n-1,-1,-1):
        p^=(x>>i)&1; r=2*r+p
    return r
def run(n):
    M=(1<<n)-1; prev=None; cnt=bad=0
    for r in range(1,1<<n):
        x=r^(r>>1)
        if x==M: continue
        rots=[((x<<k)|(x>>(n-k)))&M for k in range(n)]
        if any(rk(y,n)<r for y in rots[1:]): continue
        if prev is not None and not any(bin(prev^y).count("1")==1 for y in rots): bad+=1
        prev=x; cnt+=1
    return cnt,bad
for n in (2,3,5,7,9,11,13,15,17):
    c,b=run(n); print(n,"necklaces",c,"expected(prime)",((1<<n)-2)//n,"nonadjacent",b)
