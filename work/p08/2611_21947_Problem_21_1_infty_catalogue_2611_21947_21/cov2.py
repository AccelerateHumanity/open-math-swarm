import math
C=1.125; N=6000
small={1:1,2:1,3:1.8,5:7/3,6:2.4,7:2.6,8:2.5,9:3,10:10/3,11:3.5,13:3.4,14:14/13**.5,15:4.077,17:4.6}
def pp(q):
    if q<3 or q%2==0: return False
    p=3
    while p*p<=q and q%p: p+=2
    if p*p>q: return True
    while q%p==0:q//=p
    return q==1
import sys
def cover(PRIMEONLY,extraH=(),direct=(),C=C,N=N):
    had=[False]*(N+2);had[1]=had[2]=True;how={}
    val=[9e9]*(N+1)
    def isok(q):
        if not pp(q): return False
        return not PRIMEONLY or all(q%p for p in range(2,int(q**.5)+1))
    for n in range(4,N+1,4):
        if isok(n-1) or ((n//2-1)%4==1 and isok(n//2-1)) or n in extraH or had[n//2]: had[n]=True
        elif any(had[a] and n%a==0 and had[n//a] for a in range(4,int(n**.5)+1,4)): had[n]=True
    for n in range(1,N+1):
        if had[n]: val[n]=math.sqrt(n)
        if n%4==2 and isok(n-1): val[n]=n/math.sqrt(n-1)
        if n%4==3 and n<N and had[n+1]: val[n]=1+(n-1)/math.sqrt(n+1)
        if n in small: val[n]=min(val[n],small[n])
        if n in direct: val[n]=min(val[n],C*n**.5)
    d=val[:];bad=[]
    for n in range(3,N+1):
        for m in range(n-1,int(n*.6),-1):
            if val[m]<8e9 and val[m]+d[n-m]<d[n]: d[n]=val[m]+d[n-m]
        if d[n]>C*math.sqrt(n): bad.append((n,round(d[n]/math.sqrt(n),4))); d[n]=C*math.sqrt(n)
    return bad
if __name__=="__main__":
    for p in (True,False): print(p,cover(p))
    print(cover(False,(92,116,156,172,188,268)))
    print(cover(True,(52,92,116,156,172,188,268)))
