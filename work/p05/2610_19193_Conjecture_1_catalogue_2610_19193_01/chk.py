import sys; sys.argv=['x','1']
import io,contextlib
g={}
with contextlib.redirect_stdout(io.StringIO()): exec(open('sky.py').read(),g)
from itertools import product
def mk(fx,fy,sw,a,b,c,d):
    if fx:a,c=c,a
    if fy:b,d=d,b
    return (b,a,d,c) if sw else (a,b,c,d)
def bla(P):
    P=set(P)
    for fx,fy,sw in product((0,1),repeat=3):
        zx,ox,zy,oy=fx,1-fx,fy,1-fy
        V={v for r in P for v in r}
        inv=lambda r:[t for t in [r]]
        for a in V:
          for f in V:
            if mk(fx,fy,sw,zx,zy,a,f) not in P: continue
            for b in V:
              for d in V:
                if mk(fx,fy,sw,a,d,b,f) not in P: continue
                for c in V:
                  for e in V:
                    if all(mk(fx,fy,sw,*r) in P for r in[(c,e,ox,oy),(a,zy,ox,d),(zx,f,c,oy),(b,d,ox,e),(b,e,c,f)]): return (fx,fy,sw)
    return None
for b in g['blan']: print(bla(b), b[::-1])
