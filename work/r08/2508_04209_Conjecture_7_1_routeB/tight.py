from lpx import *
import scipy.linalg as sl
def build(core,ops):
    n=sum(core);A=np.zeros((n,n));o=0
    for c in core:A[o:o+c,o:o+c]=1;o+=c
    np.fill_diagonal(A,0);m0=n
    t=0
    for op in ops:
        n=len(A);B=np.zeros((n+1,n+1));B[:n,:n]=A
        if op=='d':B[n,:n]=B[:n,n]=1;t+=1
        A=B
    n=len(A)
    # Q: clique-mean-zero ; R: remaining top t eigvecs
    o=0;q=[]
    for c in core:
        M=np.eye(c)-1/c;u,s,_=np.linalg.svd(M);
        for j in range(c-1):
            v=np.zeros(n);v[o:o+c]=u[:,j];q.append(v)
        o+=c
    q=np.array(q).T;L=np.diag(A.sum(1))-A;PQ=q@q.T
    M=(np.eye(n)-PQ)@L@(np.eye(n)-PQ);w,V=np.linalg.eigh(M);r=V[:,n-t:]
    return np.hstack([q,r]),q.shape[1],A
if __name__=="__main__":
  for core,ops in [([2,3],'d'),([2,3],'did'),([1,3],'dd'),([1,2,4],'di'),([1,4],'idid')]:
      X,s,A=build(core,ops)
      for TS in [(0,),(1,),(2,)]:
          v,x,rh,th=cert(X,s,TS)
          if TS==(0,):print(core,ops,"rho",np.round(rh,3),"th",np.round(th,3),"pi",np.round(rh+th/2,3))
          print("  tau",TS,"val",round(v,8),"x",np.round(x[0]-x[0].min(),3))
  