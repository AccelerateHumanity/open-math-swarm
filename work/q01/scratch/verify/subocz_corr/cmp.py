import re,d
m={};g=0
for f in ['o_2.txt','o_105.txt','o_113.txt','o_117.txt','o_121.txt','o_125.txt','o_128.txt']:
    for l in open(f):
        if l.startswith('SUM'):
            a=l.split();assert a[5]=='True' and a[9]=='True';m[int(a[1])]=int(a[7]);g+=int(a[2])
t={int(a):int(b) for a,b in re.findall(r'n=(\d+) .*?Ol\(C_n\)=(\d+)',open('../../Arxiv_2612_03591_OlsonConstants/summary_2_128.txt').read())}
print(len(m),g,sorted(m)==list(range(2,129)),m==t,[(n,m[n],t[n]) for n in m if m[n]!=t.get(n)])
import math
print('deficient noncyclic',[n for n in m if m[n]<math.isqrt(2*n-1)+1 and len(list(d.groups(n)))>1], 'even formula',all(m[n]==1+math.isqrt(2*n-3) for n in m if n%2==0))
