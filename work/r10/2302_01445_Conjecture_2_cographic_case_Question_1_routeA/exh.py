"""Exhaustive: every graph on n<=7 vertices (networkx atlas) with 2n-2 edges, every partition into two
spanning trees A,B; test Question 1 by SAT, re-verify each answer on cuts; also check that the binary
matroid's circuits are exactly the bonds of G (validates the encoding)."""
import itertools,networkx as nx,sys
from networkx.generators.atlas import graph_atlas_g
from satp import solve,circuits,minimal
from cogr import mats
from cogrun import order_from,check
def is_tree(es,n):
      g=nx.Graph();g.add_nodes_from(range(n));g.add_edges_from(es);return nx.is_tree(g)
def bonds(G,n,E):
      out=set()
      for S in range(1,1<<(n-1)):
          cut=frozenset(i for i,(u,v) in enumerate(E) if (S>>u&1)!=(S>>v&1))
          H=G.copy();H.remove_edges_from([E[i] for i in cut])
          if nx.number_connected_components(H)==2:out.add(cut)
      return out
def main():
  tot=0;un=0
  for G in graph_atlas_g():
    n=G.number_of_nodes()
    if n<2 or G.number_of_edges()!=2*n-2 or not nx.is_connected(G):continue
    E=list(G.edges());m=len(E)
    for Ai in itertools.combinations(range(m),n-1):
          if 0 not in Ai:continue   # A contains edge 0: unordered pair {A,B} once
          Bi=[i for i in range(m) if i not in Ai]
          A=[E[i] for i in Ai];B=[E[i] for i in Bi]
          if not(is_tree(A,n) and is_tree(B,n)):continue
          cog,_=mats(A,B,n);r=n-1
          if tot%50==0:
              # encoding check: circuits of [I|cog] <-> bonds; index i of M = A-edge i, bit j = B-edge j
              cs=set(frozenset([Ai[i] for i in range(r) if T>>i&1]+[Bi[j] for j in range(r) if U>>j&1]) for T,U in minimal(circuits(cog),r))
              assert cs==bonds(G,n,E),(A,B)
          s,x=solve(cog);tot+=1
          if s!='SAT':un+=1;print('UNSAT',A,B,flush=True)
          else:assert check(A,B,n,order_from(x,r))
  print('pairs',tot,'unsat',un)

if __name__=='__main__':main()
