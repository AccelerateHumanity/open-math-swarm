import math
H=0.0;s=0.0
k=0
marks=[10**i for i in range(1,10)]
while True:
    k+=1;H+=1/k;s+=1/(k*H)
    if k in marks: print(k,s, s-math.log(math.log(k)))
    if k==10**9: break
