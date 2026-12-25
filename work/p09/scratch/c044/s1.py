# s_1(n) of arXiv 2606.18234: CEGAR/SAT-free exact check by pruned DFS is costly; use local search for bad multisets of size 2n+1
import random,sys,time
n=int(sys.argv[1]);T=float(sys.argv[2]);N=n*n;K=2*n+1
vals=[v for v in range(N) if v%n]
targets=[n*j for j in range(1,n)]
full=(1<<N)-1
def rot(x,v): return ((x<<v)|(x>>(N-v)))&full
def bad(ms):
    r=[1]+[0]*n
    for v in ms:
        for j in range(n,0,-1): r[j]|=rot(r[j-1],v)
    return sum((r[n]>>t)&1 for t in targets)
random.seed(1);t0=time.time();best=99
while time.time()-t0<T:
    # start from few distinct classes
    pool=random.sample(vals,random.randint(2,6)); cur=[random.choice(pool) for _ in range(K)]
    s=bad(cur);st=0
    while st<150 and s:
        i=random.randrange(K);new=cur[:]
        new[i]=random.choice(cur) if random.random()<.6 else random.choice(vals)
        if random.random()<.3: new[random.randrange(K)]=random.choice(cur)
        t=bad(new)
        if t<=s:
            st=0 if t<s else st+1; cur,s=new,t
        else: st+=1
    if s<best: best=s;print(n,'best',s,sorted(cur),flush=True)
    if s==0: break
print(n,'done best',best)
