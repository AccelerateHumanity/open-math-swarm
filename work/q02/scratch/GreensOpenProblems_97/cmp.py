from math import *
T=dict(tuple(map(int,l.split())) for l in open('counts.txt'))
src={23:128850048,25:1957725000,29:605917055356,31:13404947681712}  # recalled from OEIS A007705, not verified
for n,t in {**T,**src}.items():
    print(n,t,'computed' if n in T else 'recalled', t/(exp(3*lgamma(n+1)-2*n*log(n)+3*log(n)-1.5)))
