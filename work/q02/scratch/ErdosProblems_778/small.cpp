// exhaustive solver: ./small n p q mode ; modes: 0 clique strict Alice (wA>wB), 1 clique Alice wins ties, 2 star strict Alice
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; int n,p,q,mode,m; int eu[40],ev[40],id[9][9]; u full;
vector<vector<int>> perms; // edge perms
unordered_map<u,bool> memo[2]; vector<vector<u>> cl; // cliques by size
int om(u g){for(int k=n;k>=2;k--)for(u c:cl[k])if((c&g)==c)return k;return n?1:0;}
int dg(u g){int d[9]={0},b=0;for(int e=0;e<m;e++)if(g>>e&1)b=max({b,++d[eu[e]],++d[ev[e]]});return b;}
bool win(u r,u b){ if(mode==2)return dg(r)>dg(b); int x=om(r),y=om(b); return mode==0? x>y : x>=y;}
u canon(u r,u b){ // vertex-invariant refined canonical form
  u inv[9]; for(int v=0;v<n;v++)inv[v]=0; int c[9][9];
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)c[i][j]=i==j?3:((r>>id[i][j]&1)?1:(b>>id[i][j]&1)?2:0);
  for(int it=0;it<3;it++){u nx[9];for(int i=0;i<n;i++){u s=0;for(int j=0;j<n;j++)if(j!=i){u t=(inv[j]*4+c[i][j]+1)*0x9E3779B97F4A7C15ULL;t^=t>>29;t*=0xBF58476D1CE4E5B9ULL;t^=t>>32;s+=t;}nx[i]=s^(inv[i]*31);}memcpy(inv,nx,sizeof(u)*n);}
  int o[9];iota(o,o+n,0);sort(o,o+n,[&](int a,int b2){return inv[a]<inv[b2];});
  u best=~0ULL; // permute within classes
  function<void(int,u,u)> rec=[&](int i,u R,u B){ if(i==n){best=min(best,R|(B<<32));return;}
    int j=i;for(;j<n&&inv[o[j]]==inv[o[i]];j++){swap(o[i],o[j]);u R2=R,B2=B;for(int t=0;t<i;t++){int cc=c[o[i]][o[t]];if(cc==1)R2|=1ULL<<id[t][i];if(cc==2)B2|=1ULL<<id[t][i];}rec(i+1,R2,B2);swap(o[i],o[j]);}};
  // class ends: elements in same class contiguous and swaps stay inside class
  rec(0,0,0); return best;}
bool solve(int who,u r,u b);
bool moves(int who,u r,u b,int left,int from){ // who still has 'left' edges to take, indices >=from
  if(left==0||((r|b)==full))return solve(1-who,r,b);
  int fr=__builtin_popcountll(full&~(r|b)); (void)fr;
  for(int e=from;e<m;e++)if(!((r|b)>>e&1)){ u above=full&~(r|b)&~((1ULL<<e)-1); if(__builtin_popcountll(above)<left)break;
    bool w=who==0?moves(who,r|1ULL<<e,b,left-1,e+1):moves(who,r,b|1ULL<<e,left-1,e+1);
    if(who==0&&w)return true; if(who==1&&!w)return false;}
  return who==1;}
bool solve(int who,u r,u b){ if((r|b)==full)return win(r,b);
  u k=canon(r,b); auto it=memo[who].find(k); if(it!=memo[who].end())return it->second;
  u R=k&0xffffffffULL,B=k>>32; int f=__builtin_popcountll(full&~(R|B)); bool w=moves(who,R,B,min(who?q:p,f),0); memo[who][k]=w;return w;}
int main(int c,char**a){n=atoi(a[1]);p=atoi(a[2]);q=atoi(a[3]);mode=atoi(a[4]);m=0;for(int j=0;j<n;j++)for(int i=0;i<j;i++){eu[m]=i;ev[m]=j;id[i][j]=id[j][i]=m++;}full=(1ULL<<m)-1;cl.resize(n+1);
 for(int s=0;s<(1<<n);s++){u g=0;for(int e=0;e<m;e++)if((s>>eu[e]&1)&&(s>>ev[e]&1))g|=1ULL<<e;cl[__builtin_popcount(s)].push_back(g);}
 bool w=solve(0,0,0);printf("n=%d p=%d q=%d mode=%d AliceWins=%d states=%zu\n",n,p,q,mode,w,memo[0].size()+memo[1].size());}
