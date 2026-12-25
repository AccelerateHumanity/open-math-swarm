# deeper check of Conjectures 4,5 and the depth-2 pattern using the options within one memo
from crim import *
for n in range(1,16): print(n,g(R(n,n,n-1)),g(R(n+1,n,n-1)),len(memo),flush=True)
