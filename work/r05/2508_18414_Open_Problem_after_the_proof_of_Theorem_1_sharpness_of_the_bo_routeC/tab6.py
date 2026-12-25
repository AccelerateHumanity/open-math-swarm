from enum_lp import *
# writes for each order type on 6 points the six 5-subset tables
T6=list(itertools.combinations(range(6),3)); I6={t:a for a,t in enumerate(T6)}
T5=list(itertools.combinations(range(5),3))
cache={}
def table(c):
    if c not in cache: cache[c]=patterns(5,c)
    return cache[c]
ots=order_types(6,16); pickle.dump(ots,open('/root/lab/tmp/ot6.pkl','wb'))
with open('/root/lab/tmp/tab6.txt','w') as f:
    f.write(f"{len(ots)}\n")
    for c in ots:
        for v in range(6):
            S=[x for x in range(6) if x!=v]
            d=tuple(c[I6[tuple(S[a] for a in t)]] for t in T5)
            tb=table(d); f.write(f"{len(tb)}\n")
            for p in tb:
                code=0
                for a,t in enumerate(T5): code|=(0 if p[a]<0 else 1+t.index(p[a]))<<(2*a)
                f.write(f"{code} ")
            f.write("\n")
print('5-tables',len(cache),[len(x) for x in cache.values()][:20])
