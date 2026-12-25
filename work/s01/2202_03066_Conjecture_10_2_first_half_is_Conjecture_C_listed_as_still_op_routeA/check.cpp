#include "sq.hpp"
int main(int c,char**v){int m=atoi(v[1]);int n=m*(m+1)/2;init(n);F T,D;squares(stair(m),true,T,D);auto t=toSchur(T,n),d=toSchur(D,n);u64 h=inv(2);
 string s0,a0;for(size_t i=0;i<t.size();i++){u64 s=mul(h,add(t[i],d[i])),a=mul(h,add(t[i],d[i]?M-d[i]:0));if(!s)s0+=" "+str(parts[n][i]);if(!a)a0+=" "+str(parts[n][i]);if(n<=6)printf("%s S=%llu A=%llu\n",str(parts[n][i]).c_str(),s,a);}
 printf("k=%d n=%d #partitions=%zu\n  zero in S2:%s\n  zero in A2:%s\n",m,n,t.size(),s0.c_str(),a0.c_str());}
