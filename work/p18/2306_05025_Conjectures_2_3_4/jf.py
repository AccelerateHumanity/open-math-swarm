from sympy import *
exec(open('check1.py').read().split('for (a,b,c,d)')[0])
for (a,b,c,d) in [(2,5,4,9),(1,1,0,1),(0,3,-1,2),(1,2,1,-1)]:
    N=16; seq,R=coeffs(a,b,c,d,N)
    h=[hankel(seq,n) for n in range(8)]; hs=[hstar(seq,n) for n in range(8)]
    # paper: h_n=(n+1)x(n+1) det. define H_m = m x m det: H_0=1, H_m=h_{m-1}
    H=[Integer(1)]+h; HS=[Integer(0)]+hs   # HS_m = h*_{m-1}
    al=[H[1]*0+ (HS[1]/H[1])]  # alpha_0 = h*_0/h_0 = a_1/a_0
    alpha=[ (HS[m+1]/H[m+1]) - (HS[m]/H[m] if m>=1 else 0) for m in range(6)]
    beta=[ (H[m]*H[m+2])/H[m+1]**2 for m in range(6)]  # beta_m, m>=1 index shift: beta_n=h_{n-1}h_{n+1}/h_n^2
    pts=mult(a,b,c,d,9)
    print((a,b,c,d))
    print('  alpha_n (n=0..5):',alpha)
    print('  byn/xn-(d+1):',[ (b*pts[n][1]/pts[n][0]-(d+1)) if pts[n][0]!=0 else None for n in range(1,6)])
    print('  beta (depth m=0..5):',beta)
    print('  -b^2 x(nP):',[-b*b*pts[n][0] for n in range(1,7)])
