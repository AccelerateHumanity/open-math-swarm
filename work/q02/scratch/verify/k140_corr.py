# free-group words: lists of nonzero ints, inverse = negative
import sys,itertools
def red(w):
    o=[]
    for a in w:
        if o and o[-1]==-a:o.pop()
        else:o.append(a)
    return o
inv=lambda w:[-a for a in reversed(w)]
mul=lambda *ws:red([a for w in ws for a in w])
x,y=[1],[2]
# (A) conventions: a_n(x^-1,y) (Lean) is conj/inverse of b_n(x,y) (right-normed convention)
a=inv(x);b=x
def cyc(w):
    w=list(w)
    while len(w)>1 and w[0]==-w[-1]:w=w[1:-1]
    return w
def Y(n):return y*n if n>=0 else inv(y)*(-n)
for n in range(1,12):
    a=mul(a,y,inv(a),inv(y)); b=mul(inv(b),inv(y),b,y)
    # v_n=a_n y ; u_n=(b_n y^-1)^-1 ; claim v_n = y^(n-1) u_n y^-(n-1)
    v=mul(a,y); u=inv(mul(b,inv(y)))
    assert v==mul(Y(n-1),u,Y(1-n)),n
print("convention identity ok n<=11")
# (B) Lemma 1: letters n^(h^i)= i+1; end letters occur exactly once
c=[-1,2]
for j in range(1,13):
    for l in (1,j+1): assert sum(abs(t)==l for t in c)==1
    assert set(map(abs,c))<=set(range(1,j+2))
    sh=[t+1 if t>0 else t-1 for t in c]
    c=red(inv(c)+sh)
print("lemma1 ok j<=12")
# (C) formal n^(h^i) words really give iterated commutators
h=[3];n=[4];c=n;w=None
for j in range(1,9):
    c=mul(inv(c),inv(h),c,h)
    w=[-1,2] if j==1 else red(inv(w)+[t+1 if t>0 else t-1 for t in w])
    e=[]
    for t in w:
        i=abs(t)-1; g=inv(h)*i+(n if t>0 else inv(n))+h*i; e+=g
    assert red(e)==c
print("commutator expansion ok")
