from order import *
from peel_lib import match
import sys
d=int(sys.argv[1])
for r,rd,ch,pi in match(d):
    R=rankfn(d,ch); 
    if R!=rk(d,word(pi)): print(r,rd,ch,pi,"rule gives",word(pi))
