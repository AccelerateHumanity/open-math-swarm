// limit constant -6+E[D]: two independent killed renewal walks; D = max of partial sums of
// 1-chi_u-chi_v before either is killed. Next gap g has prob Cat(g)/4^(g+1), killed w.p. 1/2.
// hazard: with age g since last record: survive as chi=1 or record. Unkilled path weights.
#include <bits/stdc++.h>
using namespace std;
int main(){const int T=260;vector<double>c(T+2);c[0]=.25;for(int g=0;g<=T;g++)c[g+1]=c[g]*2*(2*g+1)/(g+2.)/4;
 // S[g]=P(gap>=g and not killed)+0 ; the giant gap (prob 1/2) gives only increments <=0 afterwards.
 vector<double>S(T+2);double s=.5;for(int g=0;g<=T;g++){S[g]=s;s-=c[g];}
 // state age a,b (0 = record just placed at the current position) and depth D=max-current; paths where both gaps are finite
 vector<double>st((size_t)(T+1)*(T+1)*1,0);
 // depth dimension
 int M=T+1;vector<vector<double>>f(M*M);f[0]={1.0};double E=1; // position 1: both records: +1
 for(int t=1;t<T;t++){vector<vector<double>>n(M*M);
  auto add=[&](int a,int b,size_t d,double w){auto&v=n[a*M+b];if(v.size()<=d)v.resize(d+1);v[d]+=w;};
  for(int a=0;a<t;a++)for(int b=0;b<t;b++){auto&v=f[a*M+b];if(v.empty())continue;
   double pa=c[a]/S[a],pb=c[b]/S[b],w0=(a?1:1),w1=w0;(void)w1;
   // on entering age 0 the walk must pick a finite gap: factor S[0]=1/2 is included below
   double fa=a?1:.5,fb=b?1:.5;
   for(size_t d=0;d<v.size();d++){double w=v[d]*fa*fb;if(w==0)continue;
     if(d==0)E+=w*pa*pb; add(0,0,d?d-1:0,w*pa*pb);add(a+1,0,d,w*(1-pa)*pb);add(0,b+1,d,w*pa*(1-pb));add(a+1,b+1,d+1,w*(1-pa)*(1-pb));}}
  f.swap(n);if((t&(t+1))==0||t%20==0)printf("horizon %d: -6+E[D] >= %.9f\n",t+1,E-6),fflush(stdout);}
}
