import random
# Independent verification of the key identities over F_p with random data
P=(1<<61)-1
def inv(z): return pow(z,P-2,P)
def rnd(): return random.randrange(1,P)
random.seed(7)
def consts(a,b,c,d):
    A=(a*a%P*b%P*b%P*pow(d+1,2,P) - 2*a*b%P*(2*pow(b,4,P)+b*b%P*c%P*(d+1)-pow(d+1,3,P)) + pow(b,4,P)*(c*c-4*(2*d+1)) - 2*b*b%P*c%P*pow(d+1,2,P) + pow(d+1,4,P))%P
    B=2*(a*a*b%P*b%P*(d+1) + a*b%P*(3*pow(d+1,2,P)-b*b%P*c) - 2*(pow(b,4,P)+b*b%P*c%P*(d+1)-pow(d+1,3,P)))%P
    C=(a*a*b%P*b + 6*a*b%P*(d+1) - 2*(b*b%P*c-3*pow(d+1,2,P)))%P
    D=2*(a*b+2*(d+1))%P
    F=(-(a*b%P*(d+1)+2*pow(b,4,P)-b*b%P*c+pow(d+1,2,P)))%P
    G=(2*(pow(b,4,P)-d-1)-a*b)%P
    return A,B,C,D,F,G
ok=True
for trial in range(200):
    a,b,c,d=rnd(),rnd(),rnd(),rnd()
    A,B,C,D,F,G=consts(a,b,c,d)
    ustar=(a*b%P*(d+1)-b*b%P*c+pow(d+1,2,P))%P
    # random point on curve: pick X, solve quadratic in Y (need square root); instead pick Y,X via: pick lam and use chord from (0,0)
    lam=rnd()
    X=(lam*lam+a*lam-c)%P   # third intersection x of line y=lam x with E through (0,0) twice? no:
    # line y=lam x meets E: x^3+(c-lam^2-a lam)x^2+(d-b lam)x=0 -> roots 0, r1,r2 with r1+r2=lam^2+a lam-c, r1 r2 = d-b lam
    # pick Q=(r1, lam r1): need r1 root of t^2-(lam^2+a lam-c)t+(d-b lam)=0 -> needs sqrt. Use param: choose r1 free, then solve for d:
    r1=rnd(); r2=rnd()
    s=(r1+r2)%P; pr=(r1*r2)%P
    # need lam^2+a*lam-c = s and d-b*lam = pr -> choose a,b,lam free, set c = lam^2+a lam - s, d = pr + b lam
    c=(lam*lam+a*lam-s)%P; d=(pr+b*lam)%P
    A,B,C,D,F,G=consts(a,b,c,d); ustar=(a*b%P*(d+1)-b*b%P*c+pow(d+1,2,P))%P
    X,Y=r1,(lam*r1)%P
    # check curve
    assert (Y*Y+a*X*Y+b*Y-(X**3+c*X*X+d*X))%P==0
    # Q'=Q+P
    l2=Y*inv(X)%P
    Xp=(l2*l2+a*l2-c-X)%P; Yp=(-(l2+a)*Xp-b)%P
    assert (Yp*Yp+a*Xp*Yp+b*Yp-(pow(Xp,3,P)+c*Xp*Xp+d*Xp))%P==0
    l3=Yp*inv(Xp)%P
    u=(ustar-2*b*b%P*X)%P; up=(ustar-2*b*b%P*Xp)%P
    al=(b*l2-(d+1))%P; alp=(b*l3-(d+1))%P
    k=(D+2*al)%P; kp=(D+2*alp)%P
    # I' : p'^2-R = -b^2 Xp x^2 (2+kx)(2+kp x)  as polynomials in x
    # p' = 1+(D/2)x+up x^2
    half=inv(2)
    p1=[1,D*half%P,up]  # coeffs x^0..x^2
    # square
    sq=[0]*5
    for i in range(3):
        for j in range(3): sq[i+j]=(sq[i+j]+p1[i]*p1[j])%P
    Rc=[1,D,C,B,A]
    lhs=[(sq[i]-Rc[i])%P for i in range(5)]
    rhsq=[(4)%P,(2*kp+2*k)%P,(k*kp)%P]
    rhs=[0,0]+[(-b*b%P*Xp*t)%P for t in rhsq]
    if lhs!=[t%P for t in rhs]: ok=False;print('I fail',trial)
    # II': p+p' = (1-al x)(2+k x)
    p0=[1,D*half%P,u]
    s2=[(p0[i]+p1[i])%P for i in range(3)]
    r2_=[2,(k-2*al)%P,(-al*k)%P]
    if s2!=r2_: ok=False;print('II fail',trial)
    # Somos: x(Q+P)x(Q)^2x(Q-P) = -b^2 x(Q)+abd-b^2c+d^2
    lm=(Y+b)*inv(X)%P
    Xm=(lm*lm+a*lm-c-X)%P
    if (Xp*X%P*X%P*Xm - (-b*b%P*X + a*b%P*d - b*b%P*c + d*d))%P!=0: ok=False;print('somos fail',trial)
    # base at P: lam0=d/b
    l0=d*inv(b)%P
    X2=(l0*l0+a*l0-c)%P; Y2=(-(l0+a)*X2-b)%P
    k0=(D-2)%P; u2=(ustar-2*b*b%P*X2)%P
    p2=[1,D*half%P,u2]; sq2=[0]*5
    for i in range(3):
        for j in range(3): sq2[i+j]=(sq2[i+j]+p2[i]*p2[j])%P
    l4=Y2*inv(X2)%P; k2=(D+2*(b*l4-(d+1)))%P
    lhs2=[(sq2[i]-Rc[i])%P for i in range(5)]
    rq=[4,(2*k2+2*k0)%P,(k0*k2)%P]
    rhs2=[0,0]+[(-b*b%P*X2*t)%P for t in rq]
    if lhs2!=[t%P for t in rhs2]: ok=False;print('I@P fail',trial)
    s3=[(([1,D*half%P,ustar])[i]+p2[i])%P for i in range(3)]
    r3=[2,(k0+2)%P,(k0)%P]   # (1+x)(2+k0 x) = 2+(k0+2)x+k0 x^2
    if s3!=r3: ok=False;print('II@P fail',trial)
print('ALL OK' if ok else 'FAILURES')
