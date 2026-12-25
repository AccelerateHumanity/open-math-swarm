# Check Yang Conj 6.2/6.3 (broken k-diamond, k=1,2) up to N
import sys
from math import comb
N=int(sys.argv[1])
def seq(k):
    # gen fn prod (1+q^n)/((1-q^n)^3 (1+q^{(2k+1)n}))  = (q^2;q^2)(q^{2k+1};q^{2k+1}) / ((q;q)^4 (q^{4k+2};q^{4k+2}))
    # log-derivative: q d/dq log F = sum_n c(n) q^n with c(n)= sum_{d|n} d*e_d, exponent e_d for prod (1-q^d)^{-e_d}
    K=2*k+1
    e=[0]*(N+1)
    for d in range(1,N+1):
        v=3
        if d%2==0: v-=1
        if d%K==0: v-=1
        if d%(2*K)==0: v+=1
        e[d]=v
    c=[0]*(N+1)
    for d in range(1,N+1):
        for m in range(d,N+1,d): c[m]+=d*e[d]
    a=[1]+[0]*N
    for n in range(1,N+1):
        s=0
        for j in range(1,n+1): s+=c[j]*a[n-j]
        a[n]=s//n
    return a
NL={1:[1,12,53,132,251,420,639,912,1245,1636,2091,2612,3201,3858],2:[1,10,45,106,211,354,539,774,1059,1398,1781,2240,2749,3318]}
ND={1:[1,1,20,84,194,362,594,890,1258,1700,2218,2818,3498,4264],2:[1,1,18,72,168,308,506,762,1082,1464,1914,2436,3028,3696]}
from fractions import Fraction
def detint(M):
    # Bareiss
    M=[r[:] for r in M]; n=len(M); prev=1; sign=1
    for i in range(n-1):
        if M[i][i]==0:
            sw=next((r for r in range(i+1,n) if M[r][i]),None)
            if sw is None: return 0
            M[i],M[sw]=M[sw],M[i]; sign=-sign
        for r in range(i+1,n):
            for cc in range(i+1,n):
                M[r][cc]=(M[r][cc]*M[i][i]-M[r][i]*M[i][cc])//prev
        prev=M[i][i]
    return sign*M[n-1][n-1]
for k in (1,2):
    a=seq(k)
    print("k",k,"a(10)=",a[:11],flush=True)
    for m in range(1,15):
        bad=[n for n in range(NL[k][m-1],N-2*m+1) if sum((-1)**(j+m)*comb(2*m,j)*a[n+j]*a[n+2*m-j] for j in range(2*m+1))<0]
        badb=[n for n in range(max(0,NL[k][m-1]-60),NL[k][m-1]) if sum((-1)**(j+m)*comb(2*m,j)*a[n+j]*a[n+2*m-j] for j in range(2*m+1))<0]
        print("L k=%d m=%d thr=%d violations>=thr:%s last below thr:%s"%(k,m,NL[k][m-1],bad[:5],badb[-1:] ),flush=True)
    for m in range(1,15):
        step=1 if m<=8 else 7
        bad=[]
        for n in range(max(ND[k][m-1],m),N-m,step):
            if detint([[a[n-i+j] if n-i+j>=0 else 0 for j in range(1,m+1)] for i in range(1,m+1)])<=0: bad.append(n)
        print("D k=%d m=%d violations:%s"%(k,m,bad[:5]),flush=True)
