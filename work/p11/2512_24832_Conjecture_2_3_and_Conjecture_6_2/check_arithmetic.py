from math import isqrt
for k in range(7,31):
    a=[0,1,2];i=0;L=60000
    while len(a)<L: a+= [2]*(k-3-a[i])+[3]; i+=1
    e=[0]
    for x in a: e.append(e[-1]+x)
    s=lambda n:k*n-2*e[n]
    Q=lambda n:(k-2)*(k-6)*n*n+12*(k-2)*n-4*(k-3)
    D=lambda n:s(n)**2-Q(n)
    for n in range(1,L): assert 0<=D(n)<4*s(n)-4, (k,n)
    m=0
    while True:
        N=3+(k-2)*m-e[m]
        if N+k>L: break
        assert e[N]==3+(2*k-3)*m-2*e[m] and D(N)==D(m)
        for j in range(k-2-a[m]): assert D(N+j)==D(m)+4*j*(s(m)+j) and s(N+j)==s(N)+j*(k-4)
        J=k-3-a[m]
        # last interior point vs m+1
        if m>=0: assert 4*s(N+J)-4-D(N+J)==4*s(m+1)-4-D(m+1)
        m+=1
print("ok")
