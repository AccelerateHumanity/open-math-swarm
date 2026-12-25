"""Local search for a violation of |D*(C)| <= |C| + |Stab C| in Z/e, e up to 200."""
import random,time,sys
random.seed(int(sys.argv[1])); t0=time.time(); best=-99; runs=0; eq=0
def val(e,c):
    m=(1<<e)-1; sh=lambda y:((c<<y)|(c>>(e-y)))&m if y else c
    s=[sh(y) for y in range(e)]
    d=sum(1 for y in range(e) if not c&~(s[y]|s[-y]))
    return d-bin(c).count('1')-s.count(c)
while time.time()-t0<300:
    e=random.randint(20,200); runs+=1; n=random.randint(3,e-2); kind=random.random()
    if kind<.4: c=sum(1<<i for i in random.sample(range(e),n))
    elif kind<.7:
        c=0
        for _ in range(random.randint(1,4)):
            s=random.randrange(e);g=random.choice([1,1,2,3,5,random.randrange(1,e)])
            for i in range(random.randint(1,e//3)): c|=1<<((s+g*i)%e)
    else: c=((1<<e)-1)&~sum(1<<i for i in random.sample(range(e),random.randint(1,8)))
    v=val(e,c); T=1.0
    for it in range(150):
        d=c^(1<<random.randrange(e))
        if random.random()<.4: d^=1<<random.randrange(e)
        if not d: continue
        w=val(e,d)
        if w>=v or random.random()<2.718**((w-v)/T): c,v=d,w
        T*=.97
        if v>0: print("VIOLATION",e,bin(c),v,flush=True); sys.exit()
    best=max(best,v); eq+=v==0
print("runs",runs,"best excess",best,"equality reached",eq)
