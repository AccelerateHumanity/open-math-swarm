from recipes3 import *
f=lambda cl:{k:v for k,v in cl.items() if k[1]!=2 and k[2]!=2}
cl=f(fam(3,True,(16,19)))
print("d, no blocks, norev z<=1");run(cl,'abcd',[None],(0,1),False)
print("d, no blocks, norev z<=2");run(cl,'abcd',[None],(0,1,2),False)
print("d, no blocks, rev z<=1");run(cl,'abcd',[None,'a','b','c','d'],(0,1),False)
print("d, blocks, norev, z=0,1");run(cl,'abcd',[None],(0,1),True)
