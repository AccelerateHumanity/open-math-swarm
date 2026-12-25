import math,subprocess
def run(n,V,mode=0): 
    return subprocess.run([f'/root/lab/tmp/d{n}',str(len(V)),'1','1',str(mode)],input=' '.join(str(z) for p in V for z in p),text=True,capture_output=True).stdout.strip()
pent=[(math.cos(2*math.pi*i/5),math.sin(2*math.pi*i/5)) for i in range(5)]
sq=[(1,1),(1,-1),(-1,1),(-1,-1)]
print('pentagon',run(2,pent),run(2,pent,1)); print('square',run(2,sq),run(2,sq,1))
c3=[(a,b,c) for a in(1,-1) for b in(1,-1) for c in(1,-1)]
print('cube',run(3,c3)); print('octa',run(3,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]))
print('cone pent',run(3,[(*p,0) for p in pent]+[(0,0,1)]))
print('prism pent',run(3,[(*p,h) for p in pent for h in (0,1)]))
print('bipyr',run(3,[(*p,0) for p in pent]+[(0,0,1),(0,0,-1)]))
