import sys,itertools
from collections import defaultdict
D={}
for l in open('/root/lab/tmp/all8.txt'):
    p=l.split(); i=p.index('h'); a=tuple(map(int,p[2:i])); h=tuple(map(int,p[i+1:-1])); D.setdefault((a,h),p[0])
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return tuple(r)
def lc(d): return all(d[i]*d[i]>=d[i-1]*d[i+1] for i in range(1,len(d)-1))
by=defaultdict(list)
for (a,h),g in D.items():
    if len(a)>1: by[len(a)].append((a,h,g))
print({k:len(v) for k,v in by.items()})
# products of up to 4 comps, total n <= 12
for k in (2,3,4):
  for ns in itertools.combinations_with_replacement(range(2,9),k):
    if sum(ns)>(13 if k==2 else 12): continue
    tot=1
    for n in ns: tot*=len(by[n])
    if tot>4e5: continue
    bad=0;ex=None;c=0
    for combo in itertools.product(*[by[n] for n in ns]):
        a=(1,);h=(1,)
        for x in combo: a=mul(a,x[0]);h=mul(h,x[1])
        d=tuple(x-y for x,y in zip(a,h)); c+=1
        if not lc(d): bad+=1; ex=ex or (combo,d)
    print(ns,c,'bad',bad,ex if bad else '',flush=True)
