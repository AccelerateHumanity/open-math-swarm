# New family (order n=2h, h>=14): cyclic table + gadgets X (4 rows), K (3 rows), swap pair (p,q=h)
def dX(i,b):
    # rows 0..3 of the paper's X_n; b = shifted column (0<=b<n)
    if i==0: return 3 if b in(1,5,8) else 1 if b==4 else 2 if b>10 and b%2 else 0
    if i==1: return 2 if b in(4,7,9) else 1 if b in(1,2,3,6) else 2 if b>10 and b%2 else 0
    if i==2: return 1 if b==3 else -1 if b in(2,6,9) else -2 if b in(1,4,5,8) else -2 if b>10 and b%2 else 0
    if i==3: return -1 if b in(4,5,8,9) else -2 if b in(1,3,7) else -2 if b>10 and b%2 else 0
def dK(i,b,c):
    if i==0: return 1 if b in(c,c+1) else 2 if b%2 else 0
    if i==1: return 1 if b==c else -1 if b==c+1 else 0
    if i==2: return -2 if b%2 else 0
AA=8; SH=4; C1=5; C2=9
def params(h):
    if h%2==0: return dict(X=[(0,0),(4,SH)],K=[(8,13)],t=14)
    return dict(X=[(0,0)],K=[(4,7),(7,11)],t=11)
def delta(h,r,c):
    n=2*h; P=params(h)
    for a,s in P['X']:
        if a<=r<a+4: return dX(r-a,(c-s)%n)
    for a,cc in P['K']:
        if a<=r<a+3: return dK(r-a,c,cc)
    D=h-P['t']; q=n-AA; p=q-D      # swap pair p=h+t-AA, q=2h-AA
    if D>0 and c%2:
        if r==p: return D
        if r==q: return -D
    return 0
def specials(h):
    P=params(h)
    return [(a+2,3+s) for a,s in P['X']]+[(a+1,c) for a,c in P['K']]
def check(h):
    n=2*h
    L=[[(r+c+delta(h,r,c))%n for c in range(n)] for r in range(n)]
    lat=all(len(set(x))==n for x in L) and all(len({L[r][c] for r in range(n)})==n for c in range(n))
    M=0;m=0;sp=[]
    for r in range(n):
        d=[delta(h,r,c) for c in range(n)]
        M+=max(d); m+=min(d)
        if d.count(max(d))==1: sp.append((r,d.index(max(d))))
    return lat,M-h,m+h,sp==specials(h),sp
if __name__=="__main__":
    for h in range(14,40): print(h,check(h))
