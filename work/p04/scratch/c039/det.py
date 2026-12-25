import re,sys
src=open('maxmin.py').read().replace("        piv={}","        DETS(d,orient,M);continue\n        piv={}")
from sympy import Matrix,ZZ
from sympy.polys.matrices import DomainMatrix
def DETS(d,o,M): print(d,o,"det",DomainMatrix(M.tolist(),M.shape,ZZ).convert_to(ZZ).det() if d<6 else '',flush=True)
sys.argv=['x','5']; exec(src)
