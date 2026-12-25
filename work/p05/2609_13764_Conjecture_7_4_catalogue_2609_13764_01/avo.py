# for pi avoiding Box(2143): explicit rules for rho; and structure of all solutions
from itertools import permutations
from stats_lib import avoids,J
R={}
def r1(p):
    v=p[-1]; return [x if x<v else x-1 for x in p[:-1]]          # x+ below the last value, x- above it (even right after x)
def r2(p):
    m=len(p); return [x if x<m else p[-1] for x in p[:-1]]          # doubling, last entry's partner sent next to the maximum
def r3(p):
    m=len(p); return [x-1 if x>1 else p[0]-1 for x in p[1:]]        # SW doubling
def r4(p):
    v=p[0]; return [x-1 if x>v else x for x in p[1:]]
def shift(p,k):                                                     # row u (between u,u+1): chain from the last value up to m
    m=len(p); return None
R=dict(last_split=r1,double_swap=r2,sw_swap=r3,first_split=r4)
for m in range(3,9):
    N=0;ok={k:0 for k in R};A={k:0 for k in R};allp=0;un=0;ex={}
    for p in permutations(range(1,m+1)):
        a=avoids(p);allp+=1;N+=a;f=False
        for k,r in R.items():
            g=avoids(J(p,r(p)));A[k]+=g;f|=g
            if a:
                ok[k]+=g
                if not g: ex.setdefault(k,p)
        if a: un+=f
    print(m,'avoiders',N,'rule works on avoiders',ok,'union',un,'| on all',allp,A,ex)
