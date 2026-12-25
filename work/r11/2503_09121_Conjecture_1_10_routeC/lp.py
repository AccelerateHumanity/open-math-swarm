# min total weight Y of y>=0 on B with sum_{s in A+B} min(1, sum_{b: s-b in A} y_b) >= |A|+|B|-1
import numpy as np, random, sys, time
from scipy.optimize import linprog
def Y(A,B):
    A=sorted(A);B=sorted(B);SA=set(A)
    S=sorted({a+b for a in A for b in B}); n=len(B);k=len(S)
    c=np.r_[np.ones(n),np.zeros(k)]
    M=np.zeros((k+1,n+k)); r=np.zeros(k+1)
    for i,s in enumerate(S):
        M[i,n+i]=1
        for j,b in enumerate(B):
            if s-b in SA: M[i,j]=-1
    M[k,n:]=-1; r[k]=-(len(A)+n-1)
    R=linprog(c,A_ub=M,b_ub=r,bounds=[(0,None)]*n+[(0,1)]*k,method='highs')
    return R.fun,dict(zip(B,np.round(R.x[:n],4).tolist()))
if __name__=="__main__":
    random.seed(int(sys.argv[1])); best=0
    t0=time.time()
    while time.time()-t0<float(sys.argv[2]):
        N=random.randint(4,int(sys.argv[3]))
        p=random.random(); q=random.random()
        A={x for x in range(N) if random.random()<p}|{0,N-1}; B={x for x in range(N) if random.random()<q}|{0,N-1}
        cur=-1;T=.03
        for it in range(400):
            A2,B2=set(A),set(B)
            for _ in range(random.choice([1,1,2])):
                Z=random.randrange(N)
                if random.random()<.5: A2=A2^{Z}
                else: B2=B2^{Z}
            if len(B2)<1 or len(A2)<len(B2): continue
            v,_=Y(A2,B2)
            if v>=cur or random.random()<np.exp((v-cur)/T):
                A,B,cur=A2,B2,v
                if v>best+1e-9: best=v; print(round(best,5),sorted(A),sorted(B),flush=True)
            T*=.985
