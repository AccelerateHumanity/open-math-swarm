import sys
c=open('core.lean').read()
body=c.split("namespace Swarm\n",1)[1].rsplit("end Swarm",1)[0]
h=open('hecke.lean').read()
a,b=h.split("theorem solution",1)
open('all.lean','w').write(open('defs.lean').read()+body.lstrip()+a.rstrip()+"\n"+open('exist.lean').read()+"theorem solution"+b+"\nend Swarm\n")
