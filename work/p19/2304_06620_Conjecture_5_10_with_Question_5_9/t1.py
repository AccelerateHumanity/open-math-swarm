from sat4 import *
for m in (2,4,8):
    h=A(1,0,0)+A(0,1,0)+B(0,0,1)+B(1,0,1)+B(0,1,1)+B(1,1,0)+[((0,0,m//2),0)]
    for N in (2,3):
        if run('w',N,2,[m],h,[(1,-1,0)]):break
# exact w: sigma+3w=0 (sigma 2-primary): b=-a-3w
for m in (4,8,16):
    h=A(1,0)+A(-1,-3)+B(0,1)+B(1,1)+B(-1,-2)+B(0,-3)+[((0,m//2),0)]
    for N in (2,4,6):
        if run('exact',N,1,[m],h,[(2,3)]):break
