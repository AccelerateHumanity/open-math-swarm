"""Index of mutation loops (arXiv 2610.18940, Conjecture 2): search for primitive non-degenerate loops whose
torsion T=det(1-d phi) is not an algebraic integer at some fixed point (then some I_g is not an integer).
Fixed points are encoded in unknowns y_i(0) and w_nu=1/(1+y_k(nu)); every y_i(nu) is a monomial in y(0),w,1-w."""
import random,subprocess,sys,itertools,re
from fractions import Fraction
def sg(x):return (x>0)-(x<0)
def mut(B,k):
    n=len(B);C=[r[:] for r in B]
    for i in range(n):
        for j in range(n):
            if i==k or j==k:C[i][j]=-B[i][j]
            else:C[i][j]=B[i][j]+max(B[i][k],0)*max(B[k][j],0)-max(-B[i][k],0)*max(-B[k][j],0)
    return C
def system(B,seq,perm):
    """loop: mutate along seq (labels), then relabel: y'_j=y_{perm[j]}; requires B' (perm[i],perm[j]) = B(i,j)"""
    n=len(B);L=len(seq);N=n+2*L  # exponents: y0.., w_nu, (1-w_nu)
    Y=[[int(a==i) for a in range(N)] for i in range(n)]; eqs=[];C=B
    J=[[{():1} if a==i else {} for a in range(n)] for i in range(n)]
    lines=[]
    for v,k in enumerate(seq):
        # y_k = (1-w)/w
        e=Y[k][:];e[n+v]+=1;e[n+L+v]-=1;eqs.append(e)
        Y2=[r[:] for r in Y];Y2[k]=[-x for x in Y[k]]
        M=[["1" if a==i else "0" for a in range(n)] for i in range(n)];M[k][k]="-1"
        for i in range(n):
            b=C[k][i]   # b_{ki}
            if i==k or b==0:continue
            # y_i (1+y_k^{-s})^{-b}, s=sgn b ; 1+y_k=1/w ; 1+1/y_k=1/(1-w)
            if b>0: Y2[i][n+L+v]+=b; M[i][k]="%d*w%d"%(b,v)      # dlog = b*(1/(1+y))
            else:   Y2[i][n+v]+=b;   M[i][k]="%d*(1-w%d)"%(-b,v)  # (1+y)^{|b|}=w^{-|b|}
        Y=Y2;C=mut(C,k);lines.append(M)
    for i in range(n):
        for j in range(n): assert C[perm[i]][perm[j]]==B[i][j]
    for j in range(n):
        e=Y[perm[j]][:];e[j]-=1;eqs.append(e)
    return eqs,lines,n,L
def singular(B,seq,perm,char=0):
    eqs,lines,n,L=system(B,seq,perm)
    names=["y%d"%i for i in range(n)]+["w%d"%v for v in range(L)]+["(1-w%d)"%v for v in range(L)]
    s="ring R=%d,(u,%s,%s),dp;\n"%(char,",".join("w%d"%v for v in range(L)),",".join("y%d"%i for i in range(n)))
    ps=["u*%s-1"%("*".join(names))]
    for e in eqs:
        a="*".join("%s^%d"%(m,x) for m,x in zip(names,e) if x>0) or "1"
        b="*".join("%s^%d"%(m,-x) for m,x in zip(names,e) if x<0) or "1"
        ps.append(a+"-"+b)
    s+="option(redSB);ideal I=%s;\nI=slimgb(I);I=std(I);int d=dim(I);int D=vdim(I);\"DIM\",d,D;\n"%(",\n".join(ps))
    s+="if(d==0&&D>0&&D<60){matrix J[%d][%d];matrix E=freemodule(%d);J=E;matrix M[%d][%d];\n"%(n,n,n,n,n)
    for M in lines:
        s+="M=%s;J=M*J;\n"%",".join(x for r in M for x in r)
    P=[["1" if a==perm[j] else "0" for a in range(n)] for j in range(n)]
    s+="M=%s;J=M*J;J=E-J;poly T=reduce(det(J),I);\n"%",".join(x for r in P for x in r)
    s+="ideal K=kbase(I);matrix A[D][D];int i,j;poly q;for(i=1;i<=D;i++){q=reduce(T*K[i],I);for(j=1;j<=D;j++){A[i,j]=coeffs_(q,K[j]);}}\n"
    s+="ring S=0,x,dp;matrix A=imap(R,A);\"DET\",det(A);poly c=det(x*freemodule(D)-A);\"CP\";c;}\nquit;\n"
    s="proc coeffs_(poly q,poly m){poly r=q;while(r!=0){if(leadmonom(r)==m){return(leadcoef(r));}r=r-lead(r);}return(0);}\n"+s
    try:o=subprocess.run(["Singular","-q"],input=s,capture_output=True,text=True,timeout=45).stdout
    except subprocess.TimeoutExpired:return "timeout"
    return o
if __name__=="__main__":
    B=[[0,1],[-1,0]]
    print(singular(B,[0],[1,0]))
    for m in(2,3,4):print(m,singular([[0,m],[-m,0]],[0],[1,0]))
