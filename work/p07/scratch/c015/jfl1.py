import numpy as np, itertools
def Hstar(n,a,r):
    # vertices: I_r (0..r-1), K_{a-1}, K_{n-a-r}, K_1
    A=np.zeros((n,n))
    I=list(range(r)); K=list(range(r,r+a-1)); L=list(range(r+a-1,n-1)); z=n-1
    rest=K+L+[z]
    for i in I:
        for j in rest: A[i,j]=A[j,i]=1
    for i in K:
        for j in K+L+[z]:
            if i!=j: A[i,j]=A[j,i]=1
    for i in L:
        for j in L:
            if i!=j: A[i,j]=1
    return A
for a in range(1,4):
  for r in range(1,5):
    for n in range(a+r+1, a+r+15):
      lam=max(np.linalg.eigvalsh(Hstar(n,a,r)))
      if n-2>=lam-1e-9: print("a",a,"r",r,"n",n,"lamH*",round(lam,4),"<= n-2")
