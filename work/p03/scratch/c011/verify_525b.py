# independent check of the counterexamples to Conj 5.25(b): matrices of 0-Hecke right regular action on S_n / signed perms, no shared code
from itertools import permutations
def w0(k): return tuple(range(k))[::-1]
# type A4: s1->w0{2,3}, s2->w0{1,2}*s4 , Demazure product through left sorting of one-line words in S5
def star(w,ops): # apply generators s_i (1-based) in order, each with Demazure rule
    w=list(w)
    for i in ops:
        if w[i-1]<w[i]: w[i-1],w[i]=w[i],w[i-1]
    return tuple(w)
a=[2,3,2]; b=[1,2,1,4]; e=(1,2,3,4,5)
def alt(first,second,k):
    w=e
    for t in range(k): w=star(w,first if t%2==0 else second)
    return w
L=[alt(a,b,k) for k in range(5)]; R=[alt(b,a,k) for k in range(5)]
print('B2->A4',L,R,'idempotent',star(L[1],a)==L[1],star(R[1],b)==R[1],'braid',L[4]==R[4],'distinct',len(set(L[:4]+R))==8)
# type B4 (s4 = sign change of the last entry): s1->s1, s2->s2 s4, s3->w0{3,4}
def starB(w,ops):
    w=list(w)
    for i in ops:
        if i<4:
            if w[i-1]<w[i]: w[i-1],w[i]=w[i],w[i-1]
        elif w[3]<0: w[3]=-w[3]
    return tuple(w)
G=[[1],[2,4],[3,4,3,4]]; E0=(-4,-3,-2,-1)
rel=lambda x,y,m:(lambda f:f(x,y)==f(y,x))(lambda x,y:__import__('functools').reduce(lambda w,t:starB(w,x if t%2==0 else y),range(m),E0))
print('relations',[starB(starB(E0,g),g)==starB(E0,g) for g in G],rel(G[0],G[1],3),rel(G[1],G[2],4),rel(G[0],G[2],2))
seen={E0};fr=[E0]
while fr:
    fr=[z for z in {starB(w,g) for w in fr for g in G} if z not in seen];seen|=set(fr)
print('image size',len(seen),'of |W(B3)|=48')
