a=open('A.lean').read().replace("\nend Swarm\n","")
open('full.lean','w').write(a+open('B.body').read()+open('C.body').read()+"\nend Swarm\n")
