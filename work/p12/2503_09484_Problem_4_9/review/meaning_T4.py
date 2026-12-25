# T4 of Figure 4.1; Example 4.4 of the paper gives b(4^4,3)=1, b(8,4,4,3)=6, b(12,4,3)=6, b(8,8,3)=2, b(16,3)=3
from meaning_check import *
b=show("T4",tree([(x,x+1) for x in range(1,14)]+[(7,15),(15,16),(16,17),(10,18),(10,19)]))
print([b[t] for t in ((4,4,4,4,3),(8,4,4,3),(12,4,3),(8,8,3),(16,3))])
show("S(12,10,1,1)",spider(12,10,1,1))
