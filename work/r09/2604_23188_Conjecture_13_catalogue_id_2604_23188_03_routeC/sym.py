# LB is invariant under reversal of the run-length list; also tests larger lengths
import random,lb
random.seed(3)
for _ in range(20000):
    r=random.randint(3,9);L=[random.randint(1,random.choice([2,3,9])) for _ in range(r)]
    assert lb.LB(L,lb.PyOps)==lb.LB(L[::-1],lb.PyOps),L
print('LB(L)=LB(reversed L) on 20000 random lists')
