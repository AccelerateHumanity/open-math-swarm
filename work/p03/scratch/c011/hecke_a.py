# Conj 5.25(a) type A beyond the checked range: injectivity of psi_lambda for A_r (r=8, all shapes with small blocks) via action on S_{n+1}
import sys
def test(r,m,a,b):  # blocks a, m*(r-1), b
    sz=[a]+[m]*(r-1)+[b];st=[0]
    for x in sz:st.append(st[-1]+x)
    N=st[-1];I=[(st[i],st[i+2]) for i in range(r)]
    e=tuple(range(N));idr=tuple(range(r+1));im={idr:e};fr=[idr];seen={e}
    while fr:
        nf=[]
        for w in fr:
            v=im[w]
            for i in range(r):
                if w[i]<w[i+1]:
                    u=w[:i]+(w[i+1],w[i])+w[i+2:]
                    if u not in im:
                        p,q=I[i];z=v[:p]+tuple(sorted(v[p:q],reverse=True))+v[q:]
                        if z in seen:return False
                        seen.add(z);im[u]=z;nf.append(u)
        fr=nf
    return True
for r in range(3,9):
    for m in range(1,5 if r<8 else 3):
        print(r,m,[(a,b,test(r,m,a,b)) for a in range(1,m+1) for b in range(1,m+1)],flush=True)
