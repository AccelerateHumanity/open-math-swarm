# lower DP L[m][k] <= min w_m over depth k ; upper DP X[m][k] >= max |chi(D_m)| over depth <=k
N=lambda m:m*(m+1)//2
M=400
L={};X={}
a=(1,2,2,2,1)
import functools
for m in range(1,M+1):
    Lm=[];Xm=[]
    kmax=min(N(m)-1,12*m)
    for k in range(kmax+1):
        v=1
        if m>=4 and N(m-2)>=2*k and k<len(L[m-2]): v=max(v,sum(a[j]*L[m-2][k-j] for j in range(min(4,k)+1)))
        Lm.append(v)
        if m<=2: x=1
        else:
            q=2*m-1
            g=lambda i: X[m-2][min(i,len(X[m-2])-1)]
            if k>=len(X[m-2]) and k<=N(m-2)-1: x=None
            else:
                x=g(k)+(k//q)*(g(k-q) if k>=q else 0)
                x=min(x,(N(m)//q)*X[m-2][-1]) if len(X[m-2])==N(m-2) else x
        if x is None: break
        Xm.append(x)
    L[m]=Lm[:len(Xm)];X[m]=Xm
if __name__=="__main__":
    for m in list(range(5,40))+[50,70,100,150,200,300,400]:
        good=[k for k in range(2,len(X[m])) if L[m][k]>X[m][k]]
        # longest good initial interval
        k=2
        while k<len(X[m]) and L[m][k]>X[m][k]: k+=1
        print(m,'good for 2<=k<=',k-1,'ratio',round((k-1)/m,2),'len',len(X[m]), 'at 2m-2:',L[m][2*m-2]>X[m][2*m-2] if len(X[m])>2*m-2 else None)
