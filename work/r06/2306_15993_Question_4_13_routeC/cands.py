# print candidates (a c orders) with gamma=0: no commuting pair of swaps (k a),(k' c)
import sys
seen=set()
for l in open(sys.argv[1]):
    D=l.split(); S=set(D); n=len(D[0]); al=sorted(D[0]); pos=[{x:i for i,x in enumerate(o)} for o in D]
    fx=[(a,c) for a in al for c in al if a!=c and all(p[a]<p[c] for p in pos)]
    sw=lambda o,i: o[:i]+o[i+1]+o[i]+o[i+2:]
    for a,c in fx:
        g=0; st={a:0,c:0}; ed={a:0,c:0}
        for o in D:
            m={x:[i for i in range(n-1) if x in o[i:i+2] and sw(o,i) in S] for x in (a,c)}
            g+=sum(1 for i in m[a] for j in m[c] if abs(i-j)>1)
            for x in (a,c): st[x]+=len(m[x])==2; ed[x]+=len(m[x])
        if g==0:
            for x,y in ((a,c),(c,a)):
                if st[x]<=1: print(x,y,ed[x]//2-(n-1)+len([f for f in fx if x in f]),len(D)-n*(n-1)//2-1,l.strip())
