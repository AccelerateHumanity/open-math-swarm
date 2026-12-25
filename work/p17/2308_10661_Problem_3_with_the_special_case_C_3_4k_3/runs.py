# continuous limit: labels [0,4], sums [2,6]; pair up 2J label intervals, J sum blocks. find types with >=1 free parameter
import itertools,sys
import sympy as sp, numpy as np
from scipy.optimize import linprog
def matchings(L):
    if not L: yield []; return
    a=L[0]
    for i in range(1,len(L)):
        for r in matchings(L[1:i]+L[i+1:]): yield [(a,L[i])]+r
for J in range(1,int(sys.argv[1])+1):
    n=0
    for M in matchings(list(range(2*J))):
        own={}
        for j,(a,b) in enumerate(M): own[a]=j;own[b]=j
        P=np.zeros((2*J+1,J))
        for t in range(2*J): P[t+1]=P[t]; P[t+1][own[t]]+=1
        # left ends: label interval t starts at P[t]; total length 4 => T=sum of 2l. sums start at T/2
        left=np.array([P[a]+P[b] for a,b in M])
        for perm in itertools.permutations(range(J)):
            if tuple(own[2*0:1] if 0 else ()) : pass
            A=[];cum=np.ones(J)  # T/2 = sum l
            for j in perm:
                A.append(left[j]-cum); cum=cum.copy(); cum[j]+=2
            A=np.array(A)
            r=np.linalg.matrix_rank(A)
            if J-r>=2:
                # positive nullvector?
                res=linprog(np.zeros(J),A_eq=np.vstack([A,np.ones(J)]),b_eq=[0]*J+[2],bounds=[(0.02,None)]*J)
                if res.status==0:
                    # range of l_j
                    rg=[]
                    for j in range(J):
                        c=np.zeros(J);c[j]=1
                        lo=linprog(c,A_eq=np.vstack([A,np.ones(J)]),b_eq=[0]*J+[2],bounds=[(0,None)]*J).fun
                        hi=-linprog(-c,A_eq=np.vstack([A,np.ones(J)]),b_eq=[0]*J+[2],bounds=[(0,None)]*J).fun
                        rg.append((round(lo,3),round(hi,3)))
                    n+=1
                    if n<=40: print(J,M,"sum order",perm,"dim",J-r-1,rg)
    print("J",J,"count",n,flush=True)
