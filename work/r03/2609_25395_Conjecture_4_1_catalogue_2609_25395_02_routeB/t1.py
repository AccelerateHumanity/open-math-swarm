import sys;from cox import *
C=Cox(sys.argv[1]);lim=int(sys.argv[2]);S=list(C.closed()) if lim==0 else list({C.cl(sum(1<<i for i in random.sample(range(C.N),random.randint(2,2+C.n)))) for _ in range(lim)})
print(sys.argv[1],C.N,len(C.el),len(S))
st=defaultdict(lambda:[0,0])
for A in S:
    RA=C.reach(A)
    for s in range(C.n):
        inA=A>>s&1; A0=A&~(1<<s); Rs=C.reach(C.conj(A0,s))
        for x in range(len(C.el)):
            if RA[x]:
                sx=C.lm[x][s]; xs=C.rm[x][s]; sxs=C.rm[sx][s]
                dl=C.len[sx]<C.len[x]; dr=C.len[xs]<C.len[x]
                inv = x in C.tid
                for nm,y in (('x',x),('sx',sx),('xs',xs),('sxs',sxs)):
                    k=(inA,dl,dr,nm);st[k][Rs[y]]+=1
for k in sorted(st): print("s in A" if k[0] else "s notin A","DL",k[1],"DR",k[2],k[3],"in R(sA0): no/yes",st[k])
