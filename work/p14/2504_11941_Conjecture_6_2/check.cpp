// For each graph6 line: test H~_{s-1}(Delta_k;F_2)=0 for all s>=aim(G,k)+k, Delta_k={W: nu(G[W])<k}.
// mode "full": compute reg(I(G)^[k]) by Hochster over all induced subgraphs, compare with aim+k (sanity).
#include <bits/stdc++.h>
using namespace std; typedef bitset<3432> B; typedef unsigned U;
int n; U adj[16]; static signed char nu[1<<14]; static int idx[1<<14];
int comps(U w){int c=0;while(w){U s=w&-w,f=s;while(f){int v=__builtin_ctz(f);f&=f-1;U a=adj[v]&w&~s;s|=a;f|=a;}w&=~s;c++;}return c;}
// largest s>=s0 with nonzero homology in size s (dim s-1) of the complex restricted to W; else -1
int top(U W,int k,int s0){
  int m=__builtin_popcount(W); vector<vector<U>> F(m+2);
  for(U x=W;;x=(x-1)&W){int s=__builtin_popcount(x); if(s>=s0-1&&nu[x]<k)F[s].push_back(x); if(!x)break;}
  int rk_up=0;
  for(int s=m;s>=s0;s--){
    int f=F[s].size(),rk=0;
    if(s>=1&&f){ for(size_t i=0;i<F[s-1].size();i++)idx[F[s-1][i]]=i;
      static vector<B> piv; static vector<char> has; size_t N=F[s-1].size(); if(piv.size()<N)piv.resize(N); has.assign(N,0);
      for(U x:F[s]){B c;c.reset();for(U y=x;y;y&=y-1)c.flip(idx[x^(y&-y)]);
        size_t p; while((p=c._Find_first())<N){if(!has[p]){has[p]=1;piv[p]=c;rk++;break;}c^=piv[p];}
        if(rk==f-rk_up)break; } }
    if(f-rk-rk_up>0)return s;
    rk_up=rk;}
  return -1;}
int main(int c,char**v){bool full=c>1&&string(v[1])=="full";bool q=c>1&&string(v[1])=="all";string L;long cnt=0,bad=0,lo=0;
 while(getline(cin,L)){ if(L.empty())continue; n=L[0]-63;if(n>14)return 1;memset(adj,0,sizeof adj);int b=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++,b++)if((L[1+b/6]-63)>>(5-b%6)&1)adj[i]|=1u<<j,adj[j]|=1u<<i;
  U A=(1u<<n)-1; vector<int> best(n+2,0); nu[0]=0;
  for(U w=1;w<=A;w++){int x=__builtin_ctz(w);U r=w&(w-1);int m=nu[r];for(U y=adj[x]&r;y;y&=y-1)m=max(m,nu[r^(y&-y)]+1);nu[w]=m;
    if(2*m==__builtin_popcount(w)){int e=m-comps(w);best[e+1]=max(best[e+1],m);}}
  bool iso=false;for(int i=0;i<n;i++)iso|=!adj[i];
  cnt++; int aim=0;
  for(int k=1;k<=nu[A];k++){aim=max(aim,best[k]);
   if(full){int reg=0;for(U W=1;W<=A;W++){int s=top(W,k,max(reg,0));if(s>=0)reg=max(reg,s+1);}
     // H~_{s-1}(Delta_W)!=0 -> reg(S/I)>=s, reg I>=s+1
     if(reg<aim+k){lo++;} if(reg!=aim+k){bad++;printf("%s k=%d reg=%d aim+k=%d\n",L.c_str(),k,reg,aim+k);} }
   else {if(iso)continue;int s=top(A,k,aim+k);if(s>=0){bad++;printf("BAD %s k=%d aim=%d s=%d\n",L.c_str(),k,aim,s);fflush(stdout);}}}}
 printf("graphs %ld bad %ld below %ld\n",cnt,bad,lo);}
