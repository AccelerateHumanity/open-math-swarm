# Max cut of G strong-product K2 via 3-label formula: label 0/1 (pair same side) or s (pair split)
# value = sum_edges f + #s, f(0,1)=4, f(a,a)=0, f(s,*)=2. Compare with 4*mc(G).
import itertools, networkx as nx, random
def val(G,lab):
    v=sum(1 for x in lab.values() if x==2)
    for a,b in G.edges():
        la,lb=lab[a],lab[b]
        v+= 2 if (la==2 or lb==2) else (4 if la!=lb else 0)
    return v
def best(G,labels):
    nodes=list(G); bv=-1;bl=None
    for L in itertools.product(labels,repeat=len(nodes)):
        lab=dict(zip(nodes,L)); x=val(G,lab)
        if x>bv: bv,bl=x,lab
    return bv,bl
random.seed(1)
cnt=0
for trial in range(300):
    n=random.randint(4,8)
    G=nx.gnp_random_graph(n,random.uniform(0.3,0.9),seed=trial)
    if not nx.check_planarity(G)[0] or G.number_of_edges()==0: continue
    b3,l3=best(G,[0,1,2]); b2,_=best(G,[0,1])
    if b3>b2:
        cnt+=1
        if cnt<=5: print(n,G.number_of_edges(),"mc(GxK2)=",b3," 4mc(G)=",b2, "split:",[v for v in l3 if l3[v]==2])
print("instances where split helps:",cnt)
