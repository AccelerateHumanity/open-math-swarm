# conjectured period L_f(d) (Def. 3 of arXiv 2609.18522) and preperiod K for f<=4
from fractions import Fraction as Fr
def L(f,d):
    qm=f//2; qp=(f+1)//2
    if f==2 and d==2: return 1
    if f==2 and d==6: return 2
    if f==3:
        sp={6:4,7:2,8:4,9:4,10:5,15:26}
        if d in sp: return sp[d]
        if d%6==5: return 2
    if f==4:
        if d==5: return 2
        if d==36: return 5
    if f==1 and d==3: return 4
    if d<=f-1: v=f
    else:
        k=(d-f)//(2*f)+1   # block k covers (2k-1)f .. (2k+1)f-1
        j0=d-(2*k-1)*f
        if 0<=j0<=qm: v=k*(f+1+j0)
        elif f%2==1 and j0==qp: v=qp
        elif qp+1<=j0<=qp+1+qm+1 and d<=2*k*f+2:
            j=j0-qp-1
            v=k*(f+1+qm)+qp+1-j*(k-1)
            if d==2*k*f-1 and (f<=4 or k>1): v-=k
        else:
            # (5): 2kf+3 <= d <= (2k+1)f-1
            assert 2*k*f+3<=d<=(2*k+1)*f-1,(f,d)
            v=(k+1)*(f-1)+3
            if k==1: v+=1
            if k==2 and d==4*f+3: v=3*f+1
    if f==1 and d%2==1 and d>=7: v+=(d+7)//2
    if f==2:
        if d%4==3: v+=(d+5)//4
        if d%4==0: v+=1
    if f==3:
        if d%6==4 and d>=16: v+=(d+20)//6
        if d%6==3 and d>=21: v+=4
    if f==4 and d%8==4 and d>=44: v+=(d+44)//8
    return v
