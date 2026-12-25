import itertools
from family import sc
def pre(pi):
    n=len(pi); return [t for t in ((pi[-1],)+r for r in itertools.permutations(sorted(pi[:-1]))) if sc(t)==pi]
def show(L): return "["+",\n   ".join("["+",".join(str(x-1) for x in t)+"]" for t in L)+"]"
for name,p in (("pre9",(7,6,5,4,3,2,8,1,9)),("pre8a",(6,5,4,3,2,7,1,8)),("pre8b",(7,6,5,4,3,2,1,8)),("pre5a",(4,3,2,1,5)),("pre5b",(3,2,4,1,5))):
    L=pre(p); print(name,len(L)); open("/root/lab/tmp/%s.txt"%name,"w").write(show(L))
