"""Lemma 3 of the write-up, for ALL cycle lengths b, by subset construction.
Root w; R-colours next to w: f_first=1, f_last=rho mod 3. Cycle colours c_1..c_b, labels l_1..l_{b-1} in {0,1,2}
(l_s = colour missing at the R-visit of w_s). Excess of a vertex = (number of i among its four edges) - 2.
Conditions: consecutive cycle colours differ at w_1..w_{b-1} (not required at w); excess <= 0 everywhere; for a cycle edge of colour e: x_i(u)+x_i(v) <= -1 for i != e;
for the two R-edges at w the unknown other end has worst excess 0 on the colours {1,2}, resp. {rho-1,rho}, else -1."""
def ex(*p): return tuple(p.count(i)-2 for i in range(3))
def edge(e,x,y): return all(x[i]+y[i]<=(1 if i==e else -1) for i in range(3))
def worst(*p): return tuple(0 if i in p else -1 for i in range(3))
def run(rho,verbose=True):
    first,last=1,rho%3
    # NFA state: (c_1, c_b guessed, colour of the edge leaving the current vertex, excess of current vertex)
    st0=set()
    for a in range(3):
        for z in range(3):
            xw=ex(first,last,a,z)
            if max(xw)<=0 and edge(first,xw,worst(1,2)) and edge(last,xw,worst((rho-1)%3,rho%3)): st0.add((a,z,a,xw))
    def step(S,l):
        T=set()
        for a,z,c,x in S:
            for d in range(3):
                y=ex(c,d,*[i for i in range(3) if i!=l])
                if d!=c and max(y)<=0 and edge(c,x,y): T.add((a,z,d,y))
        return frozenset(T)
    def acc(S): return any(d==z and edge(z,x,ex(first,last,a,z)) for a,z,d,x in S)
    S0=frozenset(st0); layer={S0:['']}; seen=set(); rejected=[]; b=1
    # layer b holds the subsets reachable by words of length b-1; stop when no new (subset, b mod 3) with b>=5 appears
    while layer:
        nxt={}
        for S,ws in layer.items():
            if b>=3 and (b+rho)%3 and not acc(S): rejected.append((b,ws if b<=7 else ws[:1]))
            if b>=5:
                if (S,b%3) in seen: continue
                seen.add((S,b%3))
            for l in range(3): nxt.setdefault(step(S,l),[]).extend([w+str(l) for w in (ws if b<=7 else ws[:1])])
        layer=nxt; b+=1
    return rejected,len(seen),b
if __name__=="__main__":
    for rho in range(3):
        rej,n,b=run(rho); print('rho',rho,'rejected words (b, words):',rej,'| subsets',n,'closed at b =',b)
        for x in rej: assert (x[0]+rho)%3==2 and ((x[0]==3 and rho==2 and set(x[1])<={'11','12','21','22'}) or (x[0]==4 and rho==1 and set(x[1])<={'010','212'}))
    print('Lemma 3 verified for all b >= 3')
