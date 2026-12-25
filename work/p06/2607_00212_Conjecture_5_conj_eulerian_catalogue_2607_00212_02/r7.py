from r5 import *
F=lambda A,ms:merge(fam(a,True,ms) for a in A)
print("m=2, A>=4, d, rev None"); cover(F(range(4,14),(17,20,23)),'abcd',[None],False)
print("m=2, A>=4, d, rev None/a"); cover(F(range(4,14),(17,20,23)),'abcd',[None,'a'],False)
print("m=1, A>=4, d, rev None/a"); cover(F(range(4,14),(16,19,22)),'abcd',[None,'a'],False)
