"""Own check of the infinite family (reads only the marked trees in dpm.log)."""
import re
def build(s):
    P=[None];st=[0]
    for ch in s:
        if ch==')': st.pop(); continue
        P.append(st[-1])
        if ch=='(': st.append(len(P)-1)
    assert st==[0]; n=len(P); kids=[0]*n
    for p in P[1:]: kids[p]+=1
    lv=[v for v in range(n) if not kids[v]]
    adj=[set() for _ in P]
    for v in range(1,n): adj[v].add(P[v]);adj[P[v]].add(v)
    return P,kids,lv,adj
def c6(adj):
    t=0
    def go(p):
        nonlocal t
        if len(p)==6: t+=p[0] in adj[p[-1]];return
        for w in adj[p[-1]]:
            if w>p[0] and w not in p: go(p+[w])
    for v in range(len(adj)): go([v])
    return t//2
def lens(adj,a,b,mx=5):
    o=set()
    def go(p):
        if p[-1]==b: o.add(len(p)-1);return
        if len(p)<=mx:
            for w in adj[p[-1]]:
                if w not in p: go(p+[w])
    go([a]);return o
def state(S):            # S = '(...)': its root is the vertex 0 after stripping the brackets
    P,k,lv,adj=build(S[1:-1])
    for a,b in zip(lv,lv[1:]): adj[a].add(b);adj[b].add(a)
    assert c6(adj)==0
    return lens(adj,0,lv[0]),lens(adj,0,lv[-1]),lens(adj,lv[0],lv[-1])
def halin(s):
    P,k,lv,adj=build(s); assert k[0]>=3 and all(x==0 or x>=2 for x in k[1:])
    for a,b in zip(lv,lv[1:]+lv[:1]): adj[a].add(b);adj[b].add(a)
    return len(P),sum(map(len,adj))//2,c6(adj)
pump=lambda S:'(.(..(.('+S+'....))))'
seen={}
for line in open('../dpm.log'):
    m=re.match(r'(\d+) L (\d+).* (\S*\*\S*)$',line)
    if m and 42<=int(m[1])<=53: seen[int(m[1])]=m[3]
assert sorted(seen)==list(range(42,54))
for n,s in sorted(seen.items()):
    i=s.index('*');d=0
    for j in range(i+1,len(s)):
        d+=(s[j]=='(')-(s[j]==')')
        if d==0: break
    A,S,B=s[:i],s[i+1:j+1],s[j+1:]; assert S[0]=='('
    out=[]
    for r in range(3):
        assert state(S)==({1,3,4},{4,5},{5}),state(S)
        N,e,c=halin(A+S+B); assert N==n+12*r and c==0
        out.append((N,e,5*e-8*(N-1))); S=pump(S)
    print(out)
print(halin('(((((....)(((....)(((..).)(.(..))))(....)))(....))((..).)).)..'))
