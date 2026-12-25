from dt import *;from collections import Counter
s=2**-.5
anti=lambda:[(1,0,1),(0,1,1),(-1,0,1),(0,-1,1),(s,s,-1),(-s,s,-1),(-s,-s,-1),(s,-s,-1)]
def B(h):return anti()+[(0,0,h),(0,0,-h)]
if __name__=='__main__':
    for h in [1,1.2,1.5,2,2.5,3,3.2,3.4,3.5,3.6,3.7,3.8,4,4.5,5,7,20]:
        r=d(B(h),400,full=True);print(h,round(r[0],7),sorted(Counter(np.round(r[2],4)).items())[:6],flush=True)
