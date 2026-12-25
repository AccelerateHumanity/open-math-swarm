# Lemma behind Conj 8.2 and 4.9 of 2605.26916: for every preorder on E and S subset E, the matroid M_S with
# independent sets {A: |A&I|<=|I\S| for all ideals I} has h_j = #{c in N^S: c(I&S)<=|I\S|, |c|=j}.
import itertools,random
src=open('preorders.py').read().split("from scipy")[0];exec(src)
from math import comb
bad=tot=0
def check(r,n):
    global bad,tot
    Is=ideals(r);pc=lambda x:bin(x).count('1')
    for S in range(1<<n):
        rk=n-pc(S);tot+=1
        f=[0]*(rk+1)
        for A in range(1<<n):
            if all(pc(A&I)<=pc(I&~S) for I in Is):f[pc(A)]+=1
        el=[e for e in range(n) if S>>e&1];h=[0]*(rk+1)
        for c in itertools.product(range(rk+1),repeat=len(el)):
            if sum(c)<=rk and all(sum(x for x,e in zip(c,el) if I>>e&1)<=pc(I&~S) for I in Is):h[sum(c)]+=1
        g=[sum(h[j]*comb(rk-j,k-j) for j in range(k+1)) for k in range(rk+1)]
        if f!=g:bad+=1
for n in range(1,5):
    for r in preorders(n):check(r,n)
random.seed(2)
for _ in range(60):
    n=random.choice((5,5,6));p=random.random()*.4
    r=[[i==j or random.random()<p for j in range(n)] for i in range(n)]
    for k in range(n):
        for i in range(n):
            for j in range(n): r[i][j]=r[i][j] or (r[i][k] and r[k][j])
    check(r,n)
print('checked (preorder,S):',tot,'failures',bad)
