exec(open('mtv.py').read().split('tests=[]')[0])
from itertools import product
ps=list(primerange(17,60))
def comps(w):
    for bits in product([0,1],repeat=w-1):
        out=[1]
        for b in bits:
            if b: out.append(1)
            else: out[-1]+=1
        yield tuple(out)
for w in range(2,10):
    for s in comps(w):
        sd=dual(s)
        if s>sd: continue
        a=[TA(s,p) for p in ps]; b=[TA(sd,p) for p in ps]
        if all(x==0 for x in a) and all(x==0 for x in b): continue
        if a==b: print(w,s,sd,'+')
        elif all((x+y)%p==0 for x,y,p in zip(a,b,ps)): print(w,s,sd,'-')
