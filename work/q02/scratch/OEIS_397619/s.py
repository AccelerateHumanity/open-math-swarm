import sys, random
from sympy import isprime
sys.setrecursionlimit(100000)
def find(n, tries=200):
    adj={x:[y for y in range(1,n+1) if y!=x and isprime(x*y+1)] for x in range(1,n+1)}
    for t in range(tries):
        rnd=random.Random(t)
        # randomized Posa-ish DFS with Warnsdorff
        for start in sorted(range(1,n+1),key=lambda x:len(adj[x]))[:5]:
            path=[start];used={start};steps=[0]
            def dfs():
                if len(path)==n: return True
                steps[0]+=1
                if steps[0]>20000: return False
                c=[y for y in adj[path[-1]] if y not in used]
                rnd.shuffle(c); c.sort(key=lambda y:sum(1 for z in adj[y] if z not in used))
                for y in c:
                    path.append(y);used.add(y)
                    if dfs(): return True
                    path.pop();used.discard(y)
                return False
            if dfs(): return list(path)
    return None
bad=[]
for n in range(1,int(sys.argv[1])+1):
    p=find(n)
    if p is None: bad.append(n); print("NOTFOUND",n,flush=True)
    else:
        assert sorted(p)==list(range(1,n+1)) and all(isprime(p[i]*p[i+1]+1) for i in range(n-1))
print("done; notfound:",bad)
