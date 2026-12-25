# exact alpha(C5 [] H) by max-plus transfer over independent sets of H; and own attacker search for the 4 graphs
import sys
def dec(s):
    n=ord(s[0])-63;bits=[(ord(c)-63)>>(5-i)&1 for c in s[1:] for i in range(6)];a=[0]*n;k=0
    for j in range(n):
        for i in range(j):
            if bits[k]:a[i]|=1<<j;a[j]|=1<<i
            k+=1
    return a
def alphaC5(a):
    n=len(a);I=[0]
    for v in range(n): I+=[S|1<<v for S in I if not S&a[v] ]
    ok=[[j for j in range(len(I)) if not I[i]&I[j]] for i in range(len(I))]
    w=[bin(x).count('1') for x in I];best=(0,)
    # C5 rows r0..r4 cyclic
    for s in range(len(I)):
        f={j:(w[s]+w[j],(s,j)) for j in ok[s]}
        for _ in range(3):
            g={}
            for i,(x,p) in f.items():
                for j in ok[i]:
                    if j not in g or g[j][0]<x+w[j]: g[j]=(x+w[j],p+(j,))
            f=g
        for j in ok[s]:
            if j in f and f[j][0]>best[0]: best=(f[j][0],[I[q] for q in f[j][1]])
    return best
for l in open('all.txt'):
    n,t,al,g,s=l.split()
    if s in('H?bDJqU','I?bDJrUZO','I?qdRI\\Mo','ICQeK\\wpg','IEhbtj{ro','IEhbtn{ro'):
        a=dec(s);n=len(a);b,rows=alphaC5(a);print(s,'t',t,'a',al,'g',g,'alpha(C5[]H)=',b,flush=True)
        if int(g)!=int(t):continue
        N=5*n;nb=[0]*N
        for i in range(5):
            for x in range(n):
                nb[i*n+x]=(a[x]<<i*n)|1<<((i+1)%5*n+x)|1<<((i+4)%5*n+x)
        D0=sum(r<<i*n for i,r in enumerate(rows))
        assert bin(D0).count('1')==14 and all(not(D0>>v&1 and nb[v]&D0) for v in range(N))
        memo={}
        def lose(D,d): # defender loses within d attacks
            if (D,d) in memo:return memo[D,d]
            r=False;A=[]
            for v in range(N):
                if not D>>v&1:
                    m=nb[v]&D
                    if not m:r=True;break
                    A.append((bin(m).count('1'),v,m))
            if not r and d>1:
                for _,v,m in sorted(A):
                    ok=True
                    while m:
                        u=m&-m;m^=u
                        if not lose(D^u|1<<v,d-1):ok=False;break
                    if ok:r=True;break
            memo[D,d]=r;return r
        print('  attacker wins within',next((d for d in range(1,8) if lose(D0,d)),None),flush=True)
