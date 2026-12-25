N=3*10**7
first={}
for n in range(1,N):
    v=pow(2,n+2,n)
    if v<1000 and v not in first: first[v]=n
miss=[k for k in range(1000) if k not in first]
print("missing<1000:",miss[:50],len(miss))
print([(k,first[k]) for k in range(30) if k in first])
