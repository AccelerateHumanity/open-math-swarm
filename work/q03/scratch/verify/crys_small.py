N=400000
from collections import defaultdict
d=defaultdict(set)
for a in range(3,700,2):
    for b in range(a,N//a+1,2):
        if ((a+b)**2+(a*b+1)**2)%(2*(a+1)*(b+1))==0: d[a*b].add((a,b))
# chain
S=set()
for k in range(3,2000):
    u=[1,k]
    for _ in range(60):
        u.append((k-2)*u[-1]+2-u[-2])
    for m in range(1,60):
        n=(2*u[m]-1)*(2*u[m+1]-1)
        if 1<n<=N and u[m]>=2 and u[m+1]>=2: S.add(n)
print(len(d), sorted(d)==sorted(S), [n for n in d if len(d[n])>1])
