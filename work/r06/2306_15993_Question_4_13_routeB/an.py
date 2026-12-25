import sys, itertools
D=sys.argv[1].split(); n=len(D[0]); S=set(D)
def sw(p,i): return p[:i]+p[i+1]+p[i]+p[i+2:]
A={p:[(q,p[i]+p[i+1]) for i in range(n-1) if (q:=sw(p,i)) in S] for p in D}
prs=list(itertools.combinations('0123456789'[:n],2))
v={u:{p.index(u[0])<p.index(u[1]) for p in D} for u in prs}
print('const',[''.join(u) for u in prs if len(v[u])==1])
print('cross',[''.join(u)+'x'+''.join(w) for u,w in itertools.combinations(prs,2) if len({(p.index(u[0])<p.index(u[1]),p.index(w[0])<p.index(w[1])) for p in D})==4])
L={}
for a,b,c in itertools.combinations('0123456789'[:n],3):
    for x in (a,b,c):
        for i in (1,2,3):
            if all(sorted((a,b,c),key=p.index)[i-1]!=x for p in D): L.setdefault(a+b+c,[]).append(x+'N'+str(i))
print(L)
seen=set()
st=min(D,key=lambda p:(len(A[p]),p))
def go(p,d,via):
    print('  '*d+p,via, '*' if p in seen else '')
    if p in seen: return
    seen.add(p)
    for q,x in A[p]:
        if ''.join(sorted(x))!=''.join(sorted(via)): go(q,d+1,x)
go(st,0,'')
