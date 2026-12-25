from mpmath import mp, mpf, sqrt
import itertools
mp.dps=50
best={}
for sgn in (1,-1):
  X2=(5+sgn*sqrt(5))/10
  X1=1-1/(5-1/(1-X2))
  Y1=1/(5*X2); Y2=1/(5*(1-X2))   # times h ; take H as scale, so y = H*h*Y/h... careful: y1 = h*Y1 with H=h (W=1)
  print('x',X1,X2,'y/h',Y1,Y2)
  # rectangle W x H: x coords W*X, y coords H*Y (since y1/h=Y1)
  F=[1,1]
  for i in range(60): F.append(F[-1]+F[-2])
  cand=sorted(set(c*f for f in F[5:40] for c in range(1,31)))
  def rects(W,H,x1,x2,y1,y2):
    return [(x2,y1),(W-x2,y2),(W-x1,H-y2),(x1,H-y1),(x2-x1,y2-y1)]
  res=[]
  goodW=[];goodH=[]
  for W in cand:
    e=max(abs(W*X1-round(W*X1)),abs(W*X2-round(W*X2)))
    if e*W<3: goodW.append(W)
    e=max(abs(W*Y1-round(W*Y1)),abs(W*Y2-round(W*Y2)))
    if e*W<3: goodH.append(W)
  for W in goodW:
    for H in goodH:
      if not (W/3<H<3*W) or W<1000: continue
      bx1,bx2,by1,by2=[int(round(v)) for v in (W*X1,W*X2,H*Y1,H*Y2)]
      bestd=None
      for d in itertools.product((-1,0,1),repeat=4):
        x1,x2,y1,y2=bx1+d[0],bx2+d[1],by1+d[2],by2+d[3]
        R=rects(W,H,x1,x2,y1,y2)
        if min(min(r) for r in R)<=0: continue
        S=[tuple(sorted(r)) for r in R]
        if len(set(S))<5: continue
        A=[r[0]*r[1] for r in R]; D=max(A)-min(A)
        if bestd is None or D<bestd[0]: bestd=(D,W,H,x1,x2,y1,y2)
      if bestd: res.append(bestd)
  res.sort(); print(res[:15])
