import sys
sys.argv=['x','300','1']
exec(open('lemma4.py').read())
def maxmult(s,n,j,M):
    lo=0
    for m in (1,2,3,4,5,6,8,10,15,20,30,50,100):
        if check(s,n,j,m,M): return lo
        lo=m
    return lo
for s in (4,6,8,12,16,24):
    for n in (0,1,2,4,8,20,60):
        print(s,n,"j=1:",maxmult(s,n,1,4000), "j=s/4:",maxmult(s,n,s//4,4000) if s%4==0 else '-')
