import subprocess
from functools import lru_cache
@lru_cache(None)
def cont(coins,x,y):
    if not coins: return max(x,y)
    f=lambda a,b:max(cont(tuple(t for t in coins if t!=c),a+c,b) for c in coins)
    return f(x,y)+f(y,x)
o=subprocess.run(["./v391791","2","10"],capture_output=True,text=True).stdout.split("\n")
for n in range(2,11):
    cont.cache_clear()
    r=[cont(tuple(t for t in range(1,n+1) if t!=c),c,0) for c in range(1,n+1)]
    print(n,max(r),[c+1 for c in range(n) if r[c]==max(r)],r==list(map(int,o[n-2].split(":")[1].split())))
