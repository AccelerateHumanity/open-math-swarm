# sanity: lambda=0 gives orientable embedding: no good edges; Euler char V-E+F even <=2
exec(open('emb.py').read().split('run("theta"')[0].replace("for lam in range(1<<m):","for lam in LAMS:"))
LAMS=[0]
import builtins
run("K4 lam=0",4,[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])
run("petersen lam=0",10,[(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)])
