from t9 import rep
from lib import *
from t8 import deg,straight,minext
import subprocess,sys
l=subprocess.run("grep -h 'h=2 size=37' /root/lab/tmp/g8.*|head -1",shell=True,capture_output=True,text=True).stdout
D={tuple(map(int,w)) for w in l.split(':')[1].split()}; n=8
r=min(D)
rep(D,n)
for a in {x for m in missing(D,n) for x in m}:
    best=None
    for s,v in cells(D,a).items():
        F=clone(D,a,n,s,1); m=len(addable_closure(F,n+1))-len(F)
        if m==0: print('a',a,'cell',sorted(s),len(v),'clone',len(F))
        elif len(v)<=1:
            G=minext(F,n+1); print('a',a,'cell',sorted(s),len(v),'clone',len(F),'add',m,'ext',len(G))
