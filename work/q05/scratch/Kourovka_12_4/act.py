import sys
nd=int(sys.argv[2])
src=open('super.py').read().split('for n in range(2,ND+1)')[0]; exec(src)
for n in range(2,ND+1): step(n)
from collections import Counter
for n in range(1,ND+1): print(n,D[n],sorted(Counter(MD[n]).items()))
print('table: rank of image [L_i,L_j] in L_{i+j}; and dim of kernel in L_i of action on L_j')
def rk(M):
    E=Ech(M.shape[1]); return sum(E.add(v) for v in M)
for i in range(1,ND):
    print(i,[ (rk(T[i,j].reshape(-1,D[i+j])), rk(T[i,j].reshape(D[i],-1))) for j in range(1,ND-i+1)])
