from mpmath import *
mp.dps=30
r=lambda x:(3*x+1)**2*(3*x+2)**2/(162*(x+1)**3*(2*x+1))
l=6*log(3);z2=zeta(2);z3=zeta(3)
v=[mpf(1),-l,l*l+10*z2,-(l**3+30*l*z2+84*z3)]
for k in range(5):
    print(k,[nstr(t,12) for t in v],[nstr(t*3**k,8) for t in v])
    R=[diff(r,k,j) for j in range(4)]
    v=[R[0]*v[0],R[0]*v[1]+R[1]*v[0],R[0]*v[2]+2*R[1]*v[1]+R[2]*v[0],R[0]*v[3]+3*R[1]*v[2]+3*R[2]*v[1]+R[3]*v[0]]
