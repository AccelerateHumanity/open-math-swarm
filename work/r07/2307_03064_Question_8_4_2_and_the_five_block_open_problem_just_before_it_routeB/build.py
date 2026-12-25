import sys
def body(f):
    t=open(f).read()
    k="open Matrix Finset Filter Topology"
    i=t.index(k)+len(k)
    return t[i:t.rindex("end Swarm")]
pre="import Mathlib\n\nnamespace Swarm\n\nopen Matrix Finset Filter Topology\n"
parts=sys.argv[2:]
out=pre+"".join(body(p) if p.endswith('.lean') else open(p).read() for p in parts)+"\nend Swarm\n"
open(sys.argv[1],'w').write(out)
