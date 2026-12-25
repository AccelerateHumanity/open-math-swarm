# blow up the two ends of a fixed pair (a,c) of a small domain into blocks A and C, one element at a time.
# usage: blow.py file lineno a c "sequence of A/C"  -- each step tries all windows of undetermined triples by local search
import sys,random,itertools
random.seed(int(sys.argv[6]) if len(sys.argv)>6 else 1)
WIN=[{(r+j)%6 for j in range(4)} for r in range(6)]
def pat(p,a,b,c):
    x,y,z=p[a],p[b],p[c]
    if x<y<z: return 0
    if x<z<y: return 1
    if z<x<y: return 2
    if z<y<x: return 3
    if y<z<x: return 4
    return 5
MISS=[(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,3),(1,4),(2,5)]
AL=[any(not(m>>i&1) and not(m>>j&1) for i,j in MISS) for m in range(64)]
def step(D,x,new,secs=8000):
    n=len(D[0]); els=sorted(D[0]); C=[];base=[]
    for d,o in enumerate(D):
        for i in range(n+1): C.append(o[:i]+(new,)+o[i:]); base.append(d)
    N=len(C); basemask=[sum(1<<(d*(n+1)+i) for i in range(n+1)) for d in range(len(D))]
    P=[{e:i for i,e in enumerate(o)} for o in C]; Pd=[{e:i for i,e in enumerate(o)} for o in D]
    T=list(itertools.combinations(els,2)); bp=[];W=[]
    for a,b in T:
        q=[0]*6
        for i,p in enumerate(P): q[pat(p,a,b,new)]|=1<<i
        bp.append(q)
        if x in (a,b): W.append(list(range(6)))
        else:
            S={pat(p,a,b,x) for p in Pd}; W.append([r for r in range(6) if S<=WIN[r]])
    full=(1<<N)-1
    bw=[[sum(q[k] for k in WIN[r]) for r in range(6)] for q in bp]
    pre=full
    for t in range(len(T)):
        if len(W[t])==1: pre&=bw[t][W[t][0]]
    free=[t for t in range(len(T)) if len(W[t])>1]
    def ev(w):
        cur=pre
        for t in free: cur&=bw[t][w[t]]
        lost=sum(1 for m in basemask if not cur&m); A=full
        for q in bp:
            S=sum(1<<k for k in range(6) if cur&q[k]); al=[k for k in range(6) if AL[S|1<<k]]
            if len(al)<6: A&=sum(q[k] for k in al)
        sz=cur.bit_count(); add=(A&~cur).bit_count()
        return sz+add+5*lost,sz,add,lost,cur
    found={}
    import math
    for rs in range(4):
        w=[random.choice(r) for r in W]; c=ev(w)
        for s in range(secs//4):
            Te=4*0.05**(s/(secs/4)); w2=w[:]
            for _ in range(random.choice([1,1,1,2,2,3])): t=random.choice(free); w2[t]=random.choice(W[t])
            e=ev(w2)
            if e[2]==0 and e[3]==0: found.setdefault(e[4],e[1])
            if e[0]<=c[0] or random.random()<math.exp((c[0]-e[0])/Te): w,c=w2,e
    return sorted((sz,tuple(C[i] for i in range(N) if cur>>i&1)) for cur,sz in found.items())
def fixed(D):
    els=sorted(D[0]);P=[{e:i for i,e in enumerate(o)} for o in D]
    return sum(1 for a,b in itertools.combinations(els,2) if len({p[a]<p[b] for p in P})==1)
if __name__=="__main__":
    line=open(sys.argv[1]).readlines()[int(sys.argv[2])]
    D=[tuple(o) for o in line.split()]; a,c=sys.argv[3:5]
    pool=[tuple(D)]; cnt={'A':0,'C':0}; 
    for s in sys.argv[5]:
        x,s0=(a,'A') if s=='A' else (c,'C'); cnt[s0]+=1; new=x+"'"*cnt[s0]; tw=x+"'"*(cnt[s0]-1)
        res=[]
        for E in pool: 
            for y in {x,tw}: res+=step(list(E),y,new)
        if not res: print("none for",new); break
        res=sorted(set(res)); n=len(res[0][1][0]); T=n*(n-1)//2+1
        print(n,new,"found",len(res),"sizes",[r[0] for r in res[:8]],"binom+1",T,"gaps",[r[0]-T for r in res[:8]],"fixed",[fixed(r[1]) for r in res[:4]],flush=True)
        pool=[r[1] for r in res[:3]]
    open('/root/lab/tmp/blow_%s.txt'%sys.argv[5],'w').write("\n".join(" ".join(",".join(o) for o in D) for D in pool))
