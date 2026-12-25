# enumerate all labelings of C(m,n) differing from the zigzag cycle (plus loop at k) in 4 (or 5) edges
import sys,itertools
from collections import defaultdict
def enum(k,q):
    N=4*k-1
    Z=[(i,i+2*k-1) for i in range(1,2*k+1)]+[(i,i+2*k) for i in range(1,2*k)]+[(2*k,N)]
    Zs=set(Z); inc=defaultdict(list)
    for e in Z:
        inc[e[0]].append(e);inc[e[1]].append(e)
    out=defaultdict(set)
    def match(pts,sums,acc,rem):
        if not sums:
            yield acc;return
        s=sums[0];seen=set()
        for a in range(len(pts)):
            for b in range(a+1,len(pts)):
                u,v=sorted((pts[a],pts[b]))
                if u+v==s and u!=v and (u,v) not in seen and (u,v) not in acc:
                    seen.add((u,v))
                    if (u,v) in Zs: continue
                    yield from match([p for t,p in enumerate(pts) if t not in(a,b)],sums[1:],acc+[(u,v)],rem)
    for i in range(1,k):
        a,b=k-i,k+i
        for e1 in inc[a]:
            for e2 in inc[b]:
                for ex in itertools.combinations([e for e in Z if e not in(e1,e2)],q-3):
                    rem=(e1,e2)+ex
                    pts=[k,k]+[x for e in rem for x in e]
                    pts.remove(a);pts.remove(b)
                    for add in match(pts,sorted(x+y for x,y in rem),[(a,b)],rem):
                        adj=defaultdict(list)
                        for e in Zs-set(rem)|set(add):
                            adj[e[0]].append(e[1]);adj[e[1]].append(e[0])
                        if len(adj[k])!=4: continue
                        p,c,l=k,adj[k][0],1
                        while c!=k:
                            x,y=adj[c]
                            p,c=c,(y if x==p else x);l+=1
                        first=p
                        # total check
                        rest=[z for z in adj[k] if z not in(adj[k][0],first)]
                        if len(rest)!=2: continue
                        p,c,l2=k,rest[0],1
                        while c!=k:
                            x,y=adj[c];p,c=c,(y if x==p else x);l2+=1
                        if l+l2==4*k: out[min(l,l2)].add((tuple(sorted(rem)),tuple(sorted(add))))
    return out
if __name__=="__main__":
    q=int(sys.argv[1])
    for k in map(int,sys.argv[2:]):
        o=enum(k,q)
        print("k",k,"missing",[m for m in range(3,2*k+1) if m not in o],{m:len(o[m]) for m in sorted(o)},flush=True)
