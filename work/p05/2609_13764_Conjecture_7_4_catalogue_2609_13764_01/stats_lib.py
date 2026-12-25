from itertools import permutations
from collections import Counter
import sys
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
def J(p,r):
    o=[]
    for i in range(len(p)):
        o.append(2*p[i]-1)
        if i<len(r): o.append(2*r[i])
    return o
def inv(s): return sum(s[i]>s[j] for i in range(len(s)) for j in range(i+1,len(s)))
