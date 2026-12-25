# F = directed path on k vertices (its own core): blow-up with generic class sizes, random arcs deleted; count F-degree ties
import numpy as np
rng=np.random.default_rng(1)
for k,sizes in [(4,[60,80,110,150]),(4,[120,160,220,300]),(4,[240,320,440,600]),(5,[40,55,75,100,135]),(5,[80,110,150,200,270]),(5,[160,220,300,400,540])]:
    T=[];S=[]
    for _ in range(10):
        A=[(rng.random((sizes[i],sizes[i+1]))<0.9).astype(object if 0 else np.int64) for i in range(k-1)]
        f=[np.ones(sizes[0],dtype=np.int64)]
        for M in A:f.append(f[-1]@M)
        b=[np.ones(sizes[-1],dtype=np.int64)]
        for M in A[::-1]:b.append(M@b[-1])
        d=[x*y for x,y in zip(f,b[::-1])]
        T.append(sum(map(len,d))-len(set(np.concatenate(d).tolist())));S.append(max(d[i].max()/d[i].min() for i in range(k)))
    print(k,sizes,'ties per trial',T,'max/min inside a class %.2f'%max(S))
