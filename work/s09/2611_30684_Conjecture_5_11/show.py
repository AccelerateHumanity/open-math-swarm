import sys; sys.argv=['x','5','3']
exec(open('full.py').read().split("if __name__")[0])
p=table(11)
import itertools
for par in (0,1):
  for u in range(6):
    n,d=norm(p[2*u+par][par]); print('a1',par,u,n.factor() , 'DEN',d.factor())
  M=lambda u,j:p[2*u+par].get(2*j+par,Z)
  for S in itertools.combinations(range(5),2):
    f=M(S[0],0)*M(S[1],1)+(M(S[0],1)*M(S[1],0)).neg()
    n,d=norm(f); print('a2',par,S,str(n.factor())[:700],'DEN',d.factor())
