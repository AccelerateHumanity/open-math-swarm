# exact check of a failure of Conj 5.3 (2604.06615): gamma=(1^n) vertical strip, theta=(n): E=sum_{alpha|=n} p_alpha
import sympy as sp, sys
from lor import Epoly, mono, partitions
def hess_count(coef,n,N,beta):
    M=mono(coef,n)
    def c(vec):
        key=tuple(sorted([v for v in vec if v],reverse=True)); return M.get(key,0)
    b=list(beta)+[0]*(N-len(beta))
    Q=sp.Matrix(N,N,lambda i,j:c([b[k]+(k==i)+(k==j) for k in range(N)]))
    # count positive eigenvalues exactly via inertia (Sylvester): use LDL / charpoly sign changes
    p=Q.charpoly().all_coeffs()
    # all eigenvalues real; number of positive roots = sign changes (Descartes exact for real-rooted)
    s=[x for x in p if x!=0]; ch=sum(1 for a,b2 in zip(s,s[1:]) if (a>0)!=(b2>0))
    return ch,Q
def main():
  for n in range(4,13):
      gamma=(1,)*n; coef=Epoly((n,),gamma)
      res=[]
      for N in range(2,n+3):
          worst=max(hess_count(coef,n,N,beta)[0] for beta in partitions(n-2) if len(beta)<=N)
          res.append((N,worst))
      print(n,res,flush=True)

if __name__=="__main__": main()
