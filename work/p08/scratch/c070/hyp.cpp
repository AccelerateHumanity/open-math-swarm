// anneal r-uniform d-regular hypergraphs on n vertices maximizing i_k ; args r d n secs
#include <bits/stdc++.h>
using namespace std; typedef unsigned u;
int r,d,n;
vector<long long> cnt(const vector<u>&E){ static vector<char> bad; bad.assign(1u<<n,0); for(u e:E)bad[e]=1; for(int i=0;i<n;i++)for(u s=0;s<(1u<<n);s++)if(s>>i&1)bad[s]|=bad[s^(1u<<i)]; vector<long long>c(n+1); for(u s=0;s<(1u<<n);s++)if(!bad[s])c[__builtin_popcount(s)]++; return c;}
int main(int c,char**v){ r=atoi(v[1]);d=atoi(v[2]);n=atoi(v[3]);double secs=atof(v[4]); mt19937_64 R(atoi(v[5]));
 vector<u>H; for(int o=0;o<n;o+=r*d)for(int a=0;a<d;a++)for(int j=0;j<d;j++)H.push_back((1u<<(o+a))|(((1u<<(r-1))-1)<<(o+d+j*(r-1))));
 auto h=cnt(H); printf("H:");for(auto x:h)printf(" %lld",x);puts("");
 set<int> beat; map<int,long long> gap; int m=n*d/r; auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 int kk=r+1,top=n-n/r; vector<long long> best(n+1,-1); long it=0;
 while(el()<secs){ int k=r+1+R()%max(1,top-r); 
  // start: random regular by swaps from H or random
  vector<u>E=H; auto sw=[&](vector<u>&E){ for(int t=0;t<50;t++){int i=R()%m,j=R()%m; if(i==j)continue; u a=E[i]&~E[j],b=E[j]&~E[i]; if(!a||!b)continue; auto pick=[&](u x){int q=R()%__builtin_popcount(x);while(q--)x&=x-1;return x&-x;}; u x=pick(a),y=pick(b); u e=E[i]^x^y,f=E[j]^x^y; bool ok=true; for(int q=0;q<m;q++)if(q!=i&&q!=j&&(E[q]==e||E[q]==f)){ok=false;break;} if(!ok||e==f)continue; E[i]=e;E[j]=f;return;}};
  for(int t=0;t<200;t++)sw(E);
  double cur=cnt(E)[k],T=max(1.0,0.02*h[k]); int S=n<=12?4000:600;
  for(int s=0;s<S&&el()<secs;s++,T*=(n<=12?0.9985:0.99)){ auto F=E; sw(F); auto cc=cnt(F); it++; for(int q=r+1;q<=n;q++){ best[q]=max(best[q],cc[q]); if(cc[q]>h[q]&&(cc[q]-h[q]>gap[q])){gap[q]=cc[q]-h[q]; printf("BEAT k=%d %lld>%lld:",q,cc[q],h[q]); for(u e:F){printf(" ");for(int i=0;i<n;i++)if(e>>i&1)printf("%x",i);} puts("");fflush(stdout);} }
   if(cc[k]>=cur||exp((cc[k]-cur)/T)>(R()%1000000)/1e6){E=F;cur=cc[k];} } }
 printf("%d %d %d it=%ld best:",r,d,n,it);for(auto x:best)printf(" %lld",x);puts("");}
