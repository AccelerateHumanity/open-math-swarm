import sys,itertools; sys.argv=['x','none','7']
exec(open('/home/user/open-math-swarm/work/p08/scratch/c007/t2.py').read().split("    def run(name")[0].replace("if sys.argv[1]=='sym':","if 1:"))
# small nice M = conv(+-e1,+-e2,+-e3,+-p) and with 5 pairs
seen=set(); out=[]
for d in (1,2,3):
    for q in itertools.combinations_with_replacement(range(0,5),3):
        if sum(q)<=d or np.gcd.reduce(list(q)+[d])>1: continue
        p=np.vstack([np.eye(3),np.array(q)/d])
        try: r=dctr(p,12)
        except Exception as e: continue
        out.append((r[0],q,d)); 
        if r[0]>3.01: print(r,q,d,flush=True)
out.sort(reverse=True); print(out[:12],len(out))
