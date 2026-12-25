def exts(diag):
    D={1}
    for a in reversed(diag[1:]) : # diag[0]=s_n,...,diag[-1]=1
        D={y for x in D for y in (a-x,a+x) if y>=0}
    return D
def rec(diag,seq,n,res):
    # diag top-down: s_n, gaps...
    D=exts(diag)
    m=len(seq); w=len({s*d for d in D for s in(1,-1)}); res.setdefault(m,{}).setdefault(w,[]).append(tuple(seq)) if w>=2**(m-1)-3 else None
    if m==n: return
    for d in sorted(D):
        if d>0:
            nd=[seq[-1]+d]; prev=diag
            for x in prev: nd.append(abs(nd[-1]-x))
            rec(nd,seq+[seq[-1]+d],n,res)
res={}
rec([3,1],[2,3],8,res)
for m in res: k=max(res[m]); print(m,k,2**(m-1)+1,res[m][k])
