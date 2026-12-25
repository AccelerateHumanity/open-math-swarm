def hstrips(lam,k):
    out=[]
    def rec(i,acc,left):
        if i==len(lam):
            if left==0: out.append(tuple(a for a in acc if a))
            return
        nxt=lam[i+1] if i+1<len(lam) else 0
        for t in range(min(left,lam[i]-nxt)+1): rec(i+1,acc+[lam[i]-t],left-t)
    rec(0,[],k); return out
