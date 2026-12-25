from r5 import *
cl=merge(fam(a,True,(17,20,23)) for a in range(4,14))
L=[]
cs=list(cands('abcd'))
for k,v in sorted(cl.items()):
    if any(all(check(i,m,r) for i,m in v) for r in cs if r[0] in (None,'a')): continue
    L.append(k)
print(len(L))
for rv in 'bcd':
    print(rv); cover({k:cl[k] for k in L},'abcd',[rv],False)
