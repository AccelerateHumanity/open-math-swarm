import sys
sys.set_int_max_str_digits(0)
found=[]
# exact: for each d, s with 10^(d-1)<=d^s<10^d, using integer comparisons
for d in range(2,4000):
    lo=10**(d-1); hi=10**d
    # find s by incremental multiplication from estimate
    import math
    s=max(0,int((d-1)/math.log10(d))-3); p=d**s
    while p<lo: p*=d; s+=1
    while p<hi:
        t=str(p)
        if len(t)==d and sum(map(int,t))==s: found.append((d,s,p))
        p*=d; s+=1
print(found)
