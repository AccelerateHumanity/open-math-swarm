# Exact counting condition of the theorem in writeup.md:
# Cond(r,D,E): for all p>=1 and all 0<=k<=min(r,p//2): (r-k)(p-k)+k(k+1)/2 >= min(p*D, E)
def cond(r,D,E,n):
    for p in range(1,n+1):
        for k in range(0,min(r,p//2)+1):
            f=(r-k)*(p-k)+k*(k+1)//2 if k%2==0 or (k+1)%2==0 else None
            f=(r-k)*(p-k)+(k*(k+1))//2
            if f<min(p*D,E): return False
    return True
def r0(E):
    r=0
    while r*(r+1)//2<E: r+=1
    return r
if __name__=="__main__":
    for D in range(1,9):
        fails=[]
        for n in range(D+1,40*D+40):
            if (n*D)%2: continue
            if 4*D>n+2: continue   # outside conjecture range D<=(n+2)/4
            E=n*D//2; r=r0(E)
            if r<1 or r>n-1 or not cond(r,D,E,n): fails.append(n)
        print(D, "fails at n =", fails, " (16D-3 =",16*D-3,")")
