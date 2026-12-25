#include "sq.hpp"
// test S_m >= S''*S_H + A''*A_H and A_m >= S''*A_H + A''*S_H, H=(m,1^{m-1})
int main(int c,char**v){int m=atoi(v[1]);int n=m*(m+1)/2;init(n);F T,D,T2,D2,TH,DH;squares(stair(m),true,T,D);squares(stair(m-2),true,T2,D2);P hk(m,1);hk[0]=m;squares(hk,false,TH,DH);
 auto t=toSchur(T,n),d=toSchur(D,n),t2=toSchur(prod(T2,TH),n),d2=toSchur(prod(D2,DH),n);u64 h=inv(2);auto sg=[](u64 x){return x>M/2?-(long long)(M-x):(long long)x;};int bad=0;
 for(size_t i=0;i<t.size();i++){long long s=sg(mul(h,add(t[i],d[i]))),a=sg(mul(h,add(t[i],M-d[i]))),s2=sg(mul(h,add(t2[i],d2[i]))),a2=sg(mul(h,add(t2[i],M-d2[i])));if(s<s2||a<a2)bad++;if(n<=10||(bad<=15&&(s<s2||a<a2)))printf("%s S %lld>=%lld A %lld>=%lld %s\n",str(parts[n][i]).c_str(),s,s2,a,a2,(s<s2||a<a2)?"FAIL":"");}printf("m=%d bad=%d of %zu\n",m,bad,t.size());}
