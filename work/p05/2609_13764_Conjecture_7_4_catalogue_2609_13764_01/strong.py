from itertools import permutations
import sys
sys.path.insert(0,'.')
def J(p,r):
    o=[]
    for i in range(len(p)):
        o.append(2*p[i]-1)
        if i<len(r): o.append(2*r[i])
    return o
def avoids(s):
    n=len(s)
    for k in range(3,n):
        c=s[k];H=10**9;Hp=-1;L=-1;Lp=-1
        for i in range(k-1,-1,-1):
            x=s[i]
            if x<c:
                if L<x:
                    if L>=0 and Hp>=0 and Lp<Hp: return False
                    L=x;Lp=i
            elif x<H: H=x;Hp=i
    return True
def degs(s):
    n=len(s);u=[0]*n;d=[0]*n
    for i in range(n):
        m=10**9
        for j in range(i+1,n):
            if s[i]<s[j]<m: u[i]+=1;d[j]+=1;m=s[j]
    return u,d
for m in range(2,8):
    names=['odd up<=1 & dn<=1','odd up<=1','odd min(up,dn)<=1','even min<=1','all min<=1','no edge both branching','all min<=1 & avoid','odd min<=1 & avoid']
    cnt=[0]*len(names);tot=[0]*len(names);N=0;ex=[None]*len(names);amb=0
    for p in permutations(range(1,m+1)):
        N+=1;f=[0]*len(names)
        for r in permutations(range(1,m)):
            s=J(p,r);u,d=degs(s)
            A=all(u[i]<=1 for i in range(0,len(s),2));B=all(d[i]<=1 for i in range(0,len(s),2))
            C=all(min(u[i],d[i])<=1 for i in range(0,len(s),2));D=all(min(u[i],d[i])<=1 for i in range(1,len(s),2))
            av=avoids(s) if (A or C or D) else False
            v=[A and B and av,A and av,C,D,C and D,False,C and D and av,C and av]
            for i,x in enumerate(v): f[i]+=x
        for i,x in enumerate(f):
            cnt[i]+=x>0;tot[i]+=x
            if not x and ex[i] is None: ex[i]=p
    print(m,N)
    for i,nm in enumerate(names):
        if nm!='no edge both branching': print('   %-24s pi ok %d  total %d  first failure %s'%(nm,cnt[i],tot[i],ex[i]),flush=True)
