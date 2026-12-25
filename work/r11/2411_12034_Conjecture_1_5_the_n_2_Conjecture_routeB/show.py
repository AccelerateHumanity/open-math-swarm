import itertools,random
def rem(up,at,v):
    while True:
        c=[u for u in up[v] if at[u]]
        if not c: at[v]=0; return
        b=min(c,key=lambda u:at[u]); at[v]=at[b]; v=b
def run(up,toks,seq,tr=False):
    at=list(toks);H=[list(at)]
    for t in seq: rem(up,at,at.index(t)); H.append(list(at))
    return H
if __name__=="__main__":
  random.seed(5);out=0;tot=0
  import sys;n=int(sys.argv[1])
  seen=set()
  for tries in range(3000):
    p=random.choice([.2,.3,.4,.5]);R=[[random.random()<p and i<j for j in range(n)] for i in range(n)]
    for k in range(n):
        for i in range(n):
            for j in range(n): R[i][j]|=R[i][k] and R[k][j]
    up=[[j for j in range(n) if R[i][j]] for i in range(n)]
    if R[0].count(True)<1 or str(up) in seen: continue
    seen.add(str(up))
    for s in itertools.permutations(range(1,n)):
        T=run(up,(99,)+s,range(1,n-1)); z=T[-1].index(n-1)
        if not R[0][z]: continue
        tot+=1
        Q=run(up,(0.5,)+s,[.5]+list(range(1,n-1)))
        if Q[-1].index(n-1)!=0:
            out+=1
            if out<=6: print("up",up);[print("  ",a,"   ",b) for a,b in zip(T,Q[1:])]
  print(n,out,tot)
