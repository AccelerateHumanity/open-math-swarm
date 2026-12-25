# epsilon-integrality of threshold graphs: family s1=(m+1)(m+2), r=s2=2, t1=(A^2-1)/2, A=m^2+3m+1
import sympy as sp
m,x=sp.symbols('m x'); A=m**2+3*m+1; s=A+1; r=2; t=(A**2-1)/2
Q=sp.Matrix([[s-1,0,r],[0,0,r],[s,t,r-1]])
p=(x*sp.eye(3)-Q).det()
print(sp.factor(sp.expand(p)), sp.expand(p-(x+A)*(x-m**2-2*m)*(x-m**2-4*m-3)))
import numpy as np
def eps(s1,t1,s2,t2):
    seq=[0]*s1+[1]*t1+[0]*s2+[1]*t2;n=len(seq);D=np.full((n,n),2);np.fill_diagonal(D,0)
    for j in range(n):
        if seq[j]:
            D[j,:j]=1;D[:j,j]=1
    e=D.max(1);M=np.maximum.outer(e,e);return np.where(D==M,D,0)
for q in [(7,5,6,1),(7,5,12,1),(6,12,2,3),(12,60,2,1),(20,180,2,2)]: 
    w=np.linalg.eigvalsh(eps(*q).astype(float)); print(q,sorted(set(w.round(4))))
