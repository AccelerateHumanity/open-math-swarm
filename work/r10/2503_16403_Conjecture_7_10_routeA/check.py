import sys
exec(open('c1.py').read().split('if __name')[0])
import fast
bad=tot=0
for m in S:
    for l,x in c1from(m).items():
        mm=m+(0,)*(len(l)-len(m))
        if any(a==b for a,b in zip(l,mm)): continue
        if not(all(a>b for a,b in zip(l,mm)) and all(mm[i]<=l[i+1] for i in range(len(l)-1))): 
            assert x==0; continue
        tot+=1; y=fast.c1(l,m)
        if y!=x:
            bad+=1
            if bad<20: print(l,m,x,y)
print(tot,bad)
