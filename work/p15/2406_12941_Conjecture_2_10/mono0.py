import sys
src=open('perA.py').read().split("seen=set()")[0]
exec(src)
# K=0: M(p) nondecreasing?  and by |A|: min over data
bad=0;tot=0
def rec(sch,cur):
    global bad,tot
    if sch:
        M=[0]*(n+1)
        for st,w in cur.items(): M[st[-1]]+=w
        tot+=1
        if any(M[i+1]<M[i] for i in range(1,n)):
            bad+=1
            if bad<5: print(sch,M[1:])
    if len(sch)<PL:
        for t in range((sch[-1]+1 if sch else 0)+1):
            if sch and t==0: continue
            tr=defaultdict(int)
            for st,w in cur.items(): tr[st[len(st)-t:]]+=w
            nx=step(tr)
            if nx: rec(sch+(t,),nx)
rec((),{():1}); print("K0",n,PL,bad,tot)
