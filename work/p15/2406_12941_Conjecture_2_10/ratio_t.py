from fractions import Fraction as F
from sweep_fn import seq
for n in range(1,8):
    M=24 if n<7 else 16
    T=[seq(n,t,M+1) for t in range(0,n+1)]
    bad=[(t,m) for t in range(n) for m in range(M) if T[t+1][m] and T[t+1][m+1]*T[t][m]>T[t][m+1]*T[t+1][m]]
    H=[(t,m) for t in range(1,n+1) for m in range(1,M) if n*T[t][m]-T[t][m+1]<T[t][m-1]]
    w=min((F(n*T[t][m]-T[t][m+1],T[t][m-1]),t,m) for t in range(2,n+1) for m in range(2,M) if T[t][m-1]) if n>1 else None
    print(n,"ratio-mono violations",bad[:6],len(bad),"H_m>=r_{m-1} violations",H[:5],"min H/r (t>=2,m>=2)",w and (float(w[0]),w[1:]),flush=True)
