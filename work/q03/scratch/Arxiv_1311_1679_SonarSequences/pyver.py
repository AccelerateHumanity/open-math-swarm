import sys
ms=set()
for line in open(sys.argv[1]):
    head,seq=line.split(':'); m=int(head.split()[0]); f=list(map(int,seq.split()))
    assert len(f)==m and all(0<=v<m for v in f), m
    seen=set()
    for j in range(m):
        fj=f[j]
        for i in range(j):
            key=((j-i)<<16)|(fj-f[i]+m)
            assert key not in seen, (m,i,j)
            seen.add(key)
    ms.add(m)
assert ms==set(range(1,int(sys.argv[2])+1))
print("all ok up to",sys.argv[2])
