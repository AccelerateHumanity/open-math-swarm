def tb(x,m): return (x>>m)&1
def log2(i): return i.bit_length()-1 if i>0 else 0
def kis(n):
    N=2**n; tot=0
    for k in range(2**N):
        p=1
        for j in range(1,N+1):
            for i in range(j):
                q=1
                for m in range(log2(i)+1):
                    q*= 1-tb(i,m)+tb(i,m)*tb(j,m)
                p*= max(0,1-tb(k,i)*tb(k,j)*q)
                if p==0: break
            if p==0: break
        tot+=p
    return tot
def anti(n):
    N=2**n; c=0
    for k in range(2**N):
        S=[a for a in range(N) if tb(k,a)]
        if all(not(a!=b and a&b==a) for a in S for b in S): c+=1
    return c
for n in range(5): print(n,kis(n),anti(n))
