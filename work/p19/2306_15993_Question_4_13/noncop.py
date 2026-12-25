import sys; sys.argv=['x','6']
exec(open('restr.py').read().split("c=Counter()")[0])
random.seed(1); found=0; amp=0
for k in range(900):
    D=leaf(); bad=[t for t in ts if len({trip(p,t) for p in D})<4]
    na=[(a,b) for a in range(n) for b in range(a+1,n) if all(p.index(a)<p.index(b) for p in D)]
    if na: print("NONAMPLE",len(D),na,is_max(D,n),sorted(D)); amp+=1
    if bad and found<3:
        found+=1; print("NONCOP",len(D),[(t,sorted({trip(p,t) for p in D})) for t in bad],is_max(D,n))
        if found==1: print(["".join(map(str,p)) for p in sorted(D)])
print(found,amp)
