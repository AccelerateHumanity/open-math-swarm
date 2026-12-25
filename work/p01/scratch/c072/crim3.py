from crim import *
def S(n): return tuple(range(n,0,-1))
def dr(l,i): return l[:i]+l[i+1:]
def dc(l,j): return tuple(y for y in (x-(x>=j) for x in l) if y)
# table of S_n minus two rows, S_n minus row i and column j
for n in (9,10,11,12,13):
    print('n',n,'two rows removed (i<j)')
    for i in range(n): print('  ',' '*2*i,*[g(dr(dr(S(n),j),i)) for j in range(i+1,n)])
    print('n',n,'row i, col j')
    for i in range(n): print('   ',*[g(dc(dr(S(n),i),j)) for j in range(1,n+1)])
