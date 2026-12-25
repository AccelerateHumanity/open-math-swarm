import re,sys
for line in open(sys.argv[1]):
    if not line.startswith('FOUND'): continue
    m,k=map(int,re.findall(r'm=(\d+) k=(\d+)',line)[0]); A=sorted(set(map(int,line.split(':')[1].split())))
    assert len(A)==k and all(0<=a<m for a in A)
    sig=[0]*m
    for a in A:
        for b in A: sig[(a+b)%m]+=1
    ok=min(sig)>=1 and max(sig)<=6
    gaps=[(A[(i+1)%k]-A[i])%m or m for i in range(k)]
    ev=sum(a%2==0 for a in A)
    print(m,k,'OK' if ok else 'BAD',max(sig),'G=',max(gaps),round(max(gaps)/m,3),'even=',ev,round(ev/k,3))
