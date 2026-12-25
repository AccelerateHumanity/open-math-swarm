# search: U frozen on the line, W = V\U moves; SDP for a strictly feasible (positive definite) second realization
import itertools,random,numpy as np,networkx as nx,cvxpy as cp,sys,warnings
warnings.filterwarnings("ignore")
u=lambda i:i%5; v=lambda i:5+i%5; w=10
E=set()
for i in range(5):
    for e in [(v(i),v(i+1)),(u(i),v(i-1)),(u(i),v(i+1)),(u(i),w)]: E.add(tuple(sorted(e)))
assert len(E)==20
G=nx.Graph(list(E))
seen=[];opts=[]
auts=[]
gm=nx.algorithms.isomorphism.GraphMatcher(G,G)
auts=list(gm.isomorphisms_iter()); print("aut",len(auts))
done=set()
for k in range(3,10):
  for W in itertools.combinations(range(11),k):
    U=set(range(11))-set(W)
    if all(len(set(G[x])&U)<=1 for x in W):
      c=min(tuple(sorted(a[x] for x in W)) for a in auts)
      if c in done: continue
      done.add(c)
      H=G.subgraph(U)
      print(k,W,"U=",sorted(U),"U edges",H.number_of_edges(),"cyclic",not nx.is_forest(H))
      if not nx.is_forest(H): opts.append(W)
if len(sys.argv)>1:
  random.seed(int(sys.argv[1]))
  for W in opts:
    n=len(W);U=[x for x in range(11) if x not in W];ix={x:i+1 for i,x in enumerate(W)}
    P=cp.Parameter(11);best=(-1,None);cnt=0
    Z=cp.Variable((n+1,n+1),symmetric=True);t=cp.Variable()
    N=300
    for tr in range(N):
      q=list(range(-5,6));random.shuffle(q);
      if tr%2: q=[random.randint(-20,20) for _ in range(11)]
      if len(set(q))<11: continue
      cons=[Z[0,0]==1,Z-t*np.eye(n+1)>>0]
      for (x,y) in E:
        if x in U and y in U: continue
        if x in U: x,y=y,x
        if y in U: cons.append(Z[ix[x],ix[x]]-2*q[y]*Z[0,ix[x]]+q[y]**2==(q[x]-q[y])**2)
        else: cons.append(Z[ix[x],ix[x]]+Z[ix[y],ix[y]]-2*Z[ix[x],ix[y]]==(q[x]-q[y])**2)
      pr=cp.Problem(cp.Maximize(t),cons+[t<=1])
      try: pr.solve(solver=cp.CLARABEL)
      except Exception as e: continue
      if t.value is not None and t.value>1e-4:
        cnt+=1
        if t.value>best[0]: best=(float(t.value),q,Z.value.round(3).tolist())
    print("W",W,"U",U,"feasible",cnt,"best",best[:2],flush=True)
