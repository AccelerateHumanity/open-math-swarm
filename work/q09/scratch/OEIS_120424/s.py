f=lambda x:x//2 if x%2==0 else x
import math
x,y=1,3;ev=0;hits=[]
for n in range(200000):
    if abs(x-y)==1:hits.append((n,x if x<10**9 else x.bit_length()))
    ev+=x%2==0
    if n in(10,100,1000,10000,100000,199999):print(n,ev/(n+1),x.bit_length()/(n+1))
    x,y=y,f(x)+f(y)
print(hits)
