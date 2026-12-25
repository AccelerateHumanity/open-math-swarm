# floating-point survey of R_L over brooms B_n^t (vertex 0 = centre, 1..t leaves, then path)
import numpy as np
def R(n,t):
    E=[(0,i) for i in range(1,t+2)]+[(i,i+1) for i in range(t+1,n-1)]
    L=np.zeros((n,n))
    for a,b in E: L[a,a]+=1;L[b,b]+=1;L[a,b]-=1;L[b,a]-=1
    w=np.linalg.eigvalsh(L); return w[-1]/w[1]
if __name__=="__main__":
    for n in list(range(8,62))+[100,200,400]:
        r={t:R(n,t) for t in range(1,n-1)}
        best=max(r,key=r.get); c=(n-3)//2 if n%2 else (n-4)//2
        print(n,"conjectured t",c,r[c],"best t",best,r[best],"FAIL" if best!=c else "")
