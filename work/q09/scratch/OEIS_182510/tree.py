# zeros of a mod 2^k in [0,3*2^k), by residue mod 3
K=20;N=3<<K
a=[0,1]
for n in range(2,N):a.append((a[-1]^n)-a[-2])
for k in range(1,K+1):
    T=3<<k;Z=[n for n in range(T) if a[n]%(1<<k)==0]
    print(k,[sum(z%3==r for z in Z) for r in range(3)],len(Z))
    if k>=17:print(' min nontrivial',[z for z in Z if a[z]][:6])
