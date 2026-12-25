import sys
N=int(sys.argv[1]); S=set()
k=3
while True:
    u=[1,k]; found=False
    while True:
        a,b=2*u[-2]-1,2*u[-1]-1
        if len(u)>=2 and u[-2]>=2:
            if a>1 and b>1 and a*b<=N: S.add((min(a,b),max(a,b))); found=True
            elif a*b>N and u[-1]>u[-2]: break
        nxt=(k-2)*u[-1]+2-u[-2]
        if nxt<=1: break
        u.append(nxt)
    if (2*k-1)*(2*k*k-4*k+1)>N: break
    k+=1
print(len(S))
for p in sorted(S, key=lambda p:p[0]*p[1]): print(p[0]*p[1],p[0],p[1])
