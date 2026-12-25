import numpy as np
N=200000
for m in range(1,201):
    vals=[]
    x=0
    while True:
        v=x*(x+1)//2//m
        if v>N: break
        vals.append(v); x+=1
    vals=np.unique(np.array(vals))
    a=np.zeros(N+1,bool); a[vals]=True
    s2=np.zeros(N+1,bool)
    for v in vals:
        s2[v:]|=a[:N+1-v]
    s3=np.zeros(N+1,bool)
    for v in vals:
        s3[v:]|=s2[:N+1-v]
    bad=np.where(~s3)[0]
    if len(bad): print(m,bad[:10])
print("done")
