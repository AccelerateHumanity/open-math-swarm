from radio import *
for k in (6,7,8,9,10,11):
    for p in list(range(k+1,4*k+1)):
        c=((k+1)**2+1)//2
        for H in (c-1,):
            r=solve(k,1,H,p,True,30)
            if r is not False: print(k,p,H,r,flush=True)
    print('done',k,flush=True)
