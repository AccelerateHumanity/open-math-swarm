# random test LB <= true count and F <= LB, longer runs than the exhaustive test
import random,lb,sys
random.seed(5)
for r in range(3,10):
    ex=99
    for _ in range(1500):
        k=random.choice([2,3,6,12]);L=[random.randint(1,k) if random.random()<.8 else random.randint(1,14) for _ in range(r)]
        l=lb.LB(L,lb.PyOps);t=lb.true(L);assert l<=t,(L,l,t)
        if sum(L[0::2])>=4 and sum(L[1::2])>=4: ex=min(ex,l-lb.F(L))
    print(r,'ok min LB-F',ex)
