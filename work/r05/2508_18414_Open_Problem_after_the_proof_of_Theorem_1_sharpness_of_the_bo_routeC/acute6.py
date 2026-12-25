import numpy as np,itertools,pickle
L=np.fromfile('/root/lab/tmp/leaves6.bin',dtype=np.uint64).reshape(-1,2)
h=L[:,0]; m=np.zeros(len(h),dtype=np.int64)
for t in range(20): m|=((((h>>np.uint64(2*t))&np.uint64(3))==0).astype(np.int64)<<t)
S=set(np.unique(m).tolist()); T=list(itertools.combinations(range(6),3)); ix={t:a for a,t in enumerate(T)}
perms=[[ix[tuple(sorted(p[v] for v in t))] for t in T] for p in itertools.permutations(range(6))]
seen=set();R=[]
for q in S:
    if q in seen: continue
    R.append(q)
    for p in perms: seen.add(sum(1<<p[a] for a in range(20) if q>>a&1))
print('acute hypergraphs on 6 (5-local LP superset):',len(R)); pickle.dump(R,open('/root/lab/tmp/ac6.pkl','wb'))
