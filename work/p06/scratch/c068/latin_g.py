"""Ghafari-Wanless G_n (n=4k+2, eq. (3)): check it is latin and count the row types; CP-SAT/hill climb is left to the next stage."""
import sys
def G(k):
    n=4*k+2; L=[[0]*n for _ in range(n)]; D=[[0]*n for _ in range(n)]
    for a in range(n):
        for b in range(n):
            if a in(0,5,10) and b%4==1 and b>a+1: d=4
            elif (a,b) in((5,3),(10,3),(10,7)): d=4
            elif (a,b) in((1,2),(6,6),(11,10)): d=3
            elif (a,b) in((0,3),(0,4),(5,7),(5,8),(10,11),(10,12),(15,12),(15,13),(16,12)): d=1
            elif (a,b) in((1,3),(1,4),(1,5),(6,7),(6,8),(6,9),(11,11),(11,12),(11,13),(16,13)): d=-1
            elif (a,b) in((4,2),(4,5),(9,6),(9,9),(14,10),(14,13)): d=-3
            elif a in(4,9,14) and b%4==1 and b>a+1: d=-4
            elif (a,b) in((9,3),(14,3),(14,7)): d=-4
            elif a==15 and b%2==0 and b!=12: d=2
            elif a==17 and b%2==0: d=-2
            elif 18<=a<3*k-9 and a%3==0 and b%2==0: d=2
            elif 18<=a<3*k-9 and a%3==2 and b%2==0: d=-2
            else: d=0
            D[a][b]=d; L[a][b]=(a+b+d)%n
    return n,L,D
if __name__=="__main__":
    for k in (9,10,11,12,20,41):
        n,L,D=G(k)
        ok=all(len(set(r))==n for r in L) and all(len({L[a][b] for a in range(n)})==n for b in range(n))
        print(k,n,ok,"max sum",sum(max(r) for r in D),"n/2",n//2)
