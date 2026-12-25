// hill climbing over binary matroids [I|R]: minimise number of good alternating paths (exact count by DFS, aborted above current best)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int r,W; int col[64]; mt19937_64 rng; u64 nodes,cnt,cap_;
static const u64 M[6]={0x5555555555555555ull,0x3333333333333333ull,0x0f0f0f0f0f0f0f0full,0x00ff00ff00ff00ffull,0x0000ffff0000ffffull,0xffffffffull};
static u64 U[64][64];
static inline u64 px(u64 x,int c){for(int i=0;i<6;i++)if(c>>i&1)x=((x&M[i])<<(1<<i))|((x>>(1<<i))&M[i]);return x;}
void dfs(int k,u64 used,int side){
  ++nodes; if(k==2*r){cnt++;return;}
  u64*A=U[k];u64*B=U[k?k-1:0];int bad=0,forced=-1;
  for(u64 z=~used&((1ull<<2*r)-1);z;z&=z-1){int v=__builtin_ctzll(z);int c=col[v];if(B[c>>6]>>(c&63)&1)return;if(A[c>>6]>>(c&63)&1){bad++;forced=v;}}
  if(bad>1)return; if(bad==1&&(forced>=r)!=(side==1))return;
  for(int i=0;i<r;i++){int v=i+(side?r:0);if(used>>v&1||(bad&&v!=forced))continue;int c=col[v];int h=c>>6,l=c&63;for(int w=0;w<W;w++)U[k+1][w]=A[w]|px(B[w^h],l);
    dfs(k+1,used|1ull<<v,side^1);if(cnt>cap_)return;}}
u64 count(u64 cap){W=max(1,(1<<r)>>6);memset(U,0,sizeof U);U[0][0]=1;nodes=cnt=0;cap_=cap;for(int s=0;s<2;s++){dfs(0,0,s);if(cnt>cap)break;}return cnt;}
bool inv(vector<int> v){int rk=0;for(int b=0;b<r;b++){int p=-1;for(int i=rk;i<r;i++)if(v[i]>>b&1){p=i;break;}if(p<0)return false;swap(v[p],v[rk]);for(int i=0;i<r;i++)if(i!=rk&&(v[i]>>b&1))v[i]^=v[rk];rk++;}return true;}
int main(int c,char**a){r=atoi(a[1]);int secs=atoi(a[2]);rng.seed(atoi(a[3]));for(int i=0;i<r;i++)col[i]=1<<i;auto t0=time(0);u64 glob=~0ull;
 auto set=[&](vector<int>&v){for(int i=0;i<r;i++)col[r+i]=v[i];};
 while(time(0)-t0<secs){vector<int>v(r);do{for(auto&x:v)x=rng()%(1<<r);}while(!inv(v));set(v);u64 cur=count(1e18>1?5000000:0);int stale=0;
  while(cur&&stale<8*r*r&&time(0)-t0<secs){auto w=v;int k=1+(rng()%3==0);while(k--)w[rng()%r]^=1<<(rng()%r);if(!inv(w)){stale++;continue;}set(w);u64 n=count(cur);if(n<cur)stale=0;else stale++;if(n<=cur){cur=n;v=w;}}
  if(cur<glob){glob=cur;set(v);count(1e18);printf("r=%d good=%llu nodes=%llu R:",r,cur,nodes);for(int x:v)printf(" %d",x);puts("");fflush(stdout);if(!cur)return 0;}}
 printf("r=%d best good count %llu\n",r,glob);}
