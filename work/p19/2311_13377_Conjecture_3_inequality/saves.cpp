// Saves game: query vertices adaptively; answer in/out; an "out" may be overruled at cost 1. Final kept set must be strong.
// Value <= d-1 for T implies s_{n-h}(T) >= C(n-d+1,h). Usage: nauty-gentourng -c -q N | ./saves N [lim: stop at |R|=lim, 0: use h=floor(m/2)]
#include <bits/stdc++.h>
using namespace std;typedef unsigned U;
int n;U o[16],in_[16];
U reach(U R,U s,U*a){U S=s,f=s;while(f){U g=0;for(U t=f;t;t&=t-1)g|=a[__builtin_ctz(t)];f=g&~S&R;S|=f;}return S;}
bool strong(U R){U s=R&-R;return reach(R,s,o)==R&&reach(R,s,in_)==R;}
int main(int c,char**v){n=atoi(v[1]);int lim0=c>2?atoi(v[2]):3;U F=(1u<<n)-1;string s;
 map<pair<int,int>,long long> H;map<pair<int,int>,string> ex;
 vector<signed char> W; vector<int> p3(n+1,1);for(int i=1;i<=n;i++)p3[i]=p3[i-1]*3;W.resize(p3[n]);vector<int> enc(1<<n);for(U m=0;m<=F;m++){int e=0;for(int i=0;i<n;i++)if(m>>i&1)e+=p3[i];enc[m]=e;}
 while(cin>>s){if((int)s.size()!=n*(n-1)/2)continue;memset(o,0,sizeof o);memset(in_,0,sizeof in_);int k=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){if(s[k++]=='1')o[i]|=1u<<j,in_[j]|=1u<<i;else o[j]|=1u<<i,in_[i]|=1u<<j;}
  int d=0;for(int i=0;i<n;i++){U S=1u<<i,f=S;int k=0;while(S!=F){U g=0;for(U t=f;t;t&=t-1)g|=o[__builtin_ctz(t)];f=g&~S;S|=f;k++;}d=max(d,k);}
  if(d<3)d=3; int lim=lim0?lim0:n-(n-d+1)/2;
  // iterate over D subsets by decreasing size, K subsets decreasing
  for(int sz=n-lim;sz>=0;sz--)for(U D=0;D<=F;D++)if(__builtin_popcount(D)==sz){U R=F&~D;bool st=strong(R);
    for(U K=R;;K=(K-1)&R){int r;
      if(K==R||sz==n-lim)r=st?0:50;
      else{r=99;for(U t=R&~K;t;t&=t-1){U b=t&-t;int a=W[enc[K|b]*1+2*0+enc[D]*2];int q=max(a,min((int)W[enc[K]+2*enc[D|b]],a+1));r=min(r,q);if(!r)break;}}
      W[enc[K]+2*enc[D]]=r;if(!K)break;}}
  int val=W[0];auto key=make_pair(d,val);if(!H[key]++)ex[key]=s;}
 for(auto&[k,x]:H)printf("n=%d d=%d value=%d count=%lld ex %s%s\n",n,k.first,k.second,x,ex[k].c_str(),k.second>k.first-1?"  <-- EXCEEDS d-1":"");}
