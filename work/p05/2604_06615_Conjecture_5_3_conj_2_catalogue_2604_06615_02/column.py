import sys; sys.path.insert(0,"."); sys.path.insert(0,"../scratch/c049")
sys.argv=["x","1","1"]
from search import *
for n in range(3,15):
    print(n,firstfail(mono(Epoly((n,),(1,)*n),n),n,40),flush=True)
