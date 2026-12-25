# largest D such that dim{sym C, supp F, rank p} <= min(p*D,|F|) <= codim{X: X C X^T=0} for all ranks p>=2, all F with Delta<=D, |F|<=r(r+1)/2
def cod(r,p): return min((r-k)*(p-k)+k*(k+1)//2 for k in range(0,min(r,p//2)+1))
print([(r,max(D for D in range(0,r+1) if all(min(p*D,r*(r+1)//2)<=cod(r,p) for p in range(2,12*r+9)))) for r in range(1,41)])
