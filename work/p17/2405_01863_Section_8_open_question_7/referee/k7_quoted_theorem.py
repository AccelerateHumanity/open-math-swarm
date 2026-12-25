# The characterisation quoted in arXiv:2405.01863 Sec. 6 (alternating Hamilton ab-path iff an ab-path + cycles cover) fails on K_7:
from itertools import permutations
x,p,y=0,1,2; red={(0,1),(3,4),(5,6)}|{(0,c) for c in range(3,7)}|{(2,c) for c in range(3,7)}
R=lambda a,b:(min(a,b),max(a,b)) in red   # cover: x-p-y (red,blue), cycle 3-4-5-6 (34,56 red; 45,63 blue)
bad=0
for q in permutations([1,3,4,5,6]):
    s=(x,)+q+(y,); c=[R(s[i],s[i+1]) for i in range(6)]
    bad+=all(c[i]!=c[i+1] for i in range(5))
print("cover ok:",R(0,1)and not R(1,2)and R(3,4)and not R(4,5)and R(5,6)and not R(3,6),"; alternating Hamilton x-y paths:",bad)
