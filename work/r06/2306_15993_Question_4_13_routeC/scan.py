# for candidate (domain, fixed pair) lines "a c orders...": blow up a (then c) three/four times, print gaps increments
import sys
from blow import step
from multiprocessing import Pool
def run(job):
    a,c,D,it=job; out=[]
    for x in (a,c):
        n=len(D[0]); pool=[tuple(D)]; g=[len(D)-n*(n-1)//2-1]; tw=x
        for i in range(4):
            new=x+"'"*(i+1); res=[]
            for E in pool:
                for y in {x,tw}: res+=step(list(E),y,new,it)
            tw=new
            if not res: break
            res=sorted(set(res)); n=len(res[0][1][0]); g.append(res[0][0]-n*(n-1)//2-1); pool=[r[1] for r in res[:1]]
        out.append(g)
    return a,c,out," ".join("".join(o) for o in D)
if __name__=="__main__":
    J=[]
    for l in open(sys.argv[1]):
        t=l.split(); J.append((t[0],t[1],[tuple(o) for o in t[2:]],int(sys.argv[2])))
    with Pool(3) as P:
        for a,c,o,s in P.imap_unordered(run,J):
            d2=[[g[i+2]-2*g[i+1]+g[i] for i in range(len(g)-2)] for g in o]
            print(a,c,o,"second diffs",d2,s[:0],flush=True)
            if any(len(d)==3 and d[-1]<=0 for d in d2): print("   ***",a,c,s,flush=True)
