a=[0]
for n in range(300000):
    i=a[a[n]]**2; assert i<=n; a.append(a[n-i]+1)
S=[0]
for n in range(1,len(a)): S.append(S[-1]+a[n]**2)
E=[n-S[a[n]] for n in range(len(a))]
F=[x*x for x in a]
assert all(E[n+1]==E[n-F[a[n]]]+1+F[a[n]]-F[a[n+1]] for n in range(len(a)-1))
print(a[:9],S[1024],"identity ok")
