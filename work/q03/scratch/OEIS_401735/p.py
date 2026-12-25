import re
s=open('s.cpp').read()
a=s.index('for(;j+32<=y');b=s.index('for(;j<y;j++)')
s=s[:a]+'''for(;j+64<=y;j+=64){__m512i A=_mm512_loadu_si512(a+j);
    unsigned long long m=_mm512_mask_cmpeq_epi8_mask(_mm512_cmpeq_epi8_mask(A,_mm512_loadu_si512(b+j)),A,_mm512_loadu_si512(d+j));
    while(m){F|=1ull<<a[j+__builtin_ctzll(m)];m&=m-1;}}
   '''+s[b:]
s=s.replace('x%4000==3999','x%2000==1999')
open('s512.cpp','w').write(s)
