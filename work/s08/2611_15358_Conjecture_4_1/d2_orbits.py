# Enumerate orbit representatives (under S6) of sets of triangles on 6 vertices.
import itertools, numpy as np
V=6
TR=list(itertools.combinations(range(V),3)); idx={t:i for i,t in enumerate(TR)}
N=len(TR); masks=np.arange(1<<N,dtype=np.int64)
canon=masks.copy()
for perm in itertools.permutations(range(V)):
    img=[idx[tuple(sorted(perm[v] for v in t))] for t in TR]
    out=np.zeros_like(masks)
    for byte in range(3):
        tab=np.zeros(256,dtype=np.int64)
        for b in range(256):
            m=0
            for k in range(8):
                j=8*byte+k
                if j<N and (b>>k)&1: m|=1<<img[j]
            tab[b]=m
        out|=tab[(masks>>(8*byte))&255]
    np.minimum(canon,out,out=canon)
reps=masks[canon==masks]
print(len(reps))
np.save('/root/lab/tmp/d2reps.npy',reps)
