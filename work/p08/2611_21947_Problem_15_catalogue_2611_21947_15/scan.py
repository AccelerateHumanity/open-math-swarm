import sys; sys.argv=['x','none','7']
exec(open('/home/user/open-math-swarm/work/p08/scratch/c007/t2.py').read().split("    def run(name")[0].replace("if sys.argv[1]=='sym':","if 1:"))
def run(n,p): print(n,dctr(np.array(p,float),25),flush=True)
run('hexbipyr',[[1,0,0],[0,1,0],[1,1,0],[0,0,1]])
for k in (4,5,6,7,8,16):
    run('%d-gon bipyr'%(2*k),[[np.cos(np.pi*i/k),np.sin(np.pi*i/k),0] for i in range(k)]+[[0,0,1]])
for t in (.6,1.5,2,3,5,20): run('ttt %g'%t,[[1,0,0],[0,1,0],[0,0,1],[t,t,t]])
for t in (.5,1,2,3): run('110+t %g'%t,[[1,0,0],[0,1,0],[1,1,0],[0,0,1],[t,t,1]])
run('cuboct',[[1,1,0],[1,-1,0],[0,1,1],[0,1,-1],[1,0,1],[1,0,-1]])
run('hexprism verts',[[1,0,1],[0,1,1],[1,1,1],[1,0,-1],[0,1,-1],[1,1,-1]])
run('rhomb',[[1,1,1],[1,1,-1],[1,-1,1],[-1,1,1],[2,0,0],[0,2,0],[0,0,2]])
