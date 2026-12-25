N=10**36; c=0; k=5
while True:
    p,q=k,(k-1)**2; m=1; got=False
    while True:
        p,q=q,(k-2)*q+2-p
        n=(2*p-1)*(2*q-1)
        if n>N: break
        c+=1; got=True
    if not got: break
    k+=1
print(c,k)
