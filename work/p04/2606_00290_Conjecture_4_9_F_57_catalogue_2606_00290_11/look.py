from numeric import *
def readsol(fn,sizes,nH):
    X=[np.zeros((s,s)) for s in sizes]; s=np.zeros(nH+1)
    with open(fn) as f:
        y=np.array(list(map(float,f.readline().split())))
        for l in f:
            m,b,i,j,v=l.split()
            if m!='2': continue
            b,i,j=int(b)-1,int(i)-1,int(j)-1;v=float(v)
            if b<len(sizes): X[b][i,j]=X[b][j,i]=v
            else: s[i]=v
    return y,X,s
if __name__=="__main__":
    Bs=np.load(T+'Bs.npy',allow_pickle=True); sizes=[B.shape[1] for B in Bs]
    y,X,s=readsol(T+sys.argv[1],sizes,len(d['adjs']))
    print('lambda',s[-1],s[-1]-lam)
    for (t,x) in zip(d['types'],X):
        w=np.linalg.eigvalsh(x); print(t,len(w),' '.join('%.1e'%z for z in w[:12]),'| %.1e'%w[-1])
    sp=[issplit(A) for A in d['adjs']]
    print('split slack max',max(s[i] for i in range(1044) if sp[i]))
    ns=sorted(s[i] for i in range(1044) if not sp[i]); print('nonsplit slack',ns[:40])
