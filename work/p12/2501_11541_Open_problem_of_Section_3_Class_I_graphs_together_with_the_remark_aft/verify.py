# Independent check: closure of the trapped colourings under non-increasing single-edge recolourings.
import networkx as nx
def psi(E,c):
    d={}
    for (u,v),x in zip(E,c):
        for w in(u,v): d[w,x]=d.get((w,x),0)+1
    return sum(t*(t-1)//2 for t in d.values())
def closure(E,k,start):
    E=list(E); seen={tuple(start)}; st=[tuple(start)]
    while st:
        s=st.pop(); p=psi(E,s)
        for i in range(len(E)):
            for a in range(k):
                if a!=s[i]:
                    t=s[:i]+(a,)+s[i+1:]
                    if t not in seen and psi(E,t)<=p: seen.add(t); st.append(t)
    return seen
def report(name,E,k,start,good):
    G=nx.Graph(E); assert G.number_of_edges()==len(E)
    assert max(d for _,d in G.degree())==k and psi(E,good)==0 and set(good)<=set(range(k))
    S=closure(E,k,start)
    print(name,"n=%d m=%d Delta=%d connected=%s regular=%s closure=%d potentials=%s"%(len(G),len(E),k,nx.is_connected(G),nx.is_regular(G),len(S),sorted({psi(E,s) for s in S})))
# 8 vertices
E8=[(0,1),(0,2),(1,2),(0,3),(1,4),(2,5),(6,3),(3,4),(4,5),(5,7)]
report("H8",E8,3,(0,0,1,2,2,2,0,1,0,1),(2,1,0,0,1,2,1,2,0,1))
# 12 vertices: cube with two antipodal vertices truncated
E12=[(0,1),(1,2),(0,2),(3,4),(4,5),(3,5)]+[(6+i,6+(i+1)%6) for i in range(6)]+[(0,6),(1,8),(2,10),(3,7),(4,9),(5,11)]
def proper(E,k):
    c=[]
    def f(i):
        if i==len(E): return True
        for a in range(k):
            if all(not(set(E[i])&set(E[j])) or c[j]!=a for j in range(i)):
                c.append(a)
                if f(i+1): return True
                c.pop()
        return False
    assert f(0); return tuple(c)
t12=(0,1,0,0,1,0)+(0,1)*3+(2,)*6; g12=proper(E12,3)
report("H12",E12,3,t12,g12)
# regular examples H12 x K_{t,t}
for t in (1,2):
    q=[(i,t+j,3+(i+j)%t) for i in range(t) for j in range(t)]
    E=[];s=[];g=[]
    for y in range(2*t):
        for (u,v),a,b in zip(E12,t12,g12): E.append(((u,y),(v,y)));s.append(a if y==0 else b);g.append(b)
    for x in range(12):
        for i,j,c in q: E.append(((x,i),(x,j)));s.append(c);g.append(c)
    report("H12xK%d,%d"%(t,t),E,3+t,tuple(s),tuple(g))
