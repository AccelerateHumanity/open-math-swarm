"""For fixed n and 1<=t<=n-2 (vs t+1<=n-1): find k with max_S V^{t+1}_S(k) <= min_S V^t_S(k),
S over all reachable states; with the check for m<k this proves mpf_{m,n}(t+1)<=mpf_{m,n}(t) for ALL m."""
import sys
def build(n,t):
    idx={():0};st=[()];tr=[]
    i=0
    while i<len(st):
        s=st[i];occ=set(s);a=0;L=[]
        for x in range(1,n+1):
            a+=1
            if x in occ: continue
            d=(s+(x,))[-t:]
            if d not in idx: idx[d]=len(st);st.append(d)
            L.append((idx[d],a));a=0
        tr.append(L);i+=1
    return tr
def vecs(tr):
    v=[1]*len(tr)
    while True:
        yield v
        v=[sum(w*v[j] for j,w in L) for L in tr]
for n in range(int(sys.argv[1]),int(sys.argv[2])+1):
    T={t:build(n,t) for t in range(1,n)}
    for t in range(1,n-1):
        for k,(v,u) in enumerate(zip(vecs(T[t]),vecs(T[t+1]))):
            assert u[0]<=v[0]           # base cases m=k
            if k and max(u)<=min(v): print(f"n={n} t={t}->{t+1}: k={k} max={max(u)} min={min(v)} OK for all m",flush=True);break
            if k>150: print("no k",n,t);break
