B={0,4,12}; N=16
def go(seq,P,ordered):
    cnt=[0]*6; cnt[len(seq)]=1
    if len(seq)==5: return cnt
    st = seq[-1] if (ordered and seq) else 0
    for a in range(st,N):
        Q=[(p+a)%N for p in P]
        if any(q in B for q in Q): continue
        c=go(seq+[a],P+Q,ordered)
        cnt=[x+y for x,y in zip(cnt,c)]
    return cnt
print("ordered tuples per length",go([],[0],False))
print("nondecreasing per length",go([],[0],True))
