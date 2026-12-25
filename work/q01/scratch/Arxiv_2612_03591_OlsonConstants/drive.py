import subprocess,sys,math
from concurrent.futures import ThreadPoolExecutor
lo,hi,TL=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]
def groups(n,m=None):
    # invariant factor lists d1|d2|...|dr (all >1), product n
    if n==1: yield []; return
    for d in range(2,n+1):
        if n%d==0 and (m is None or m%d==0):
            for g in groups(n//d,d): yield g+[d]
def run(k,g):
    o=subprocess.run(['./zsfg',TL,str(k)]+[str(x) for x in g],capture_output=True,text=True).stdout.strip()
    print(o,flush=True); return 'FOUND' if 'FOUND' in o else 'none' if ' none ' in o else 'TIMEOUT'
def one(n):
    kE=math.isqrt(2*n-1)+1   # ceil(sqrt(2n))
    G=[g for g in groups(n)]; assert [n] in G
    r=[run(kE,g) for g in G]
    k=kE-1
    while run(k,[n])!='FOUND': k-=1
    s=['implied' if k+1==kE else run(k+1,g) for g in G if g!=[n]]
    print(f"SUMMARY n={n} groups={len(G)} kE={kE} erdos={'OK' if set(r)=={'none'} else r} Ol(C_n)={k+1} subocz={'OK' if set(s)<={'none','implied'} else s}",flush=True)
with ThreadPoolExecutor(2) as ex: list(ex.map(one,range(lo,hi+1)))
