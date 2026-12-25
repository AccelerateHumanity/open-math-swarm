// Exact test: does a graph on n<=16 vertices have a K6 minor?
#pragma once
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <algorithm>
typedef uint16_t u16;
#define PC __builtin_popcount
struct S{u16 a[16],sep[16];};
// alive: current blobs; mk: blobs declared to be final branch sets.
// We look for SPANNING models (exist whenever the connected graph has a K6 minor).
static bool rec(const S&s,u16 alive,u16 mk){
  int n=PC(alive);
  if(n<6)return false;
  int e2=0,best=-1,bd=99;
  for(u16 m=alive;m;m&=m-1){int v=__builtin_ctz(m);int d=PC(s.a[v]);e2+=d;
    if(!(mk>>v&1)){ if(d<bd){bd=d;best=v;} } else if(d<5) return false;}
  if(e2>=2*(4*n-9))return true;      // Mader's bound, valid for n>=6
  if(e2<2*(15+n-6))return false;     // each contraction loses at least one edge
  if(n==6)return false;              // 15 edges on 6 vertices caught above
  if(best<0)return false;            // n>6 blobs all final: not a 6-part model
  int v=best;
  // contract v with u
  S t; u16 seps=s.sep[v];
  u16 cand=s.a[v]&~mk&~seps;
  int ord[16],k=0;for(u16 m=cand;m;m&=m-1)ord[k++]=__builtin_ctz(m);
  std::sort(ord,ord+k,[&](int x,int y){int p=PC(s.a[x]&s.a[v]),q=PC(s.a[y]&s.a[v]);return p<q||(p==q&&x<y);});
  S cur=s;
  for(int i=0;i<k;i++){int u=ord[i];
    t=cur; u16 bv=1<<v,bu=1<<u;
    t.a[u]=(t.a[u]|t.a[v])&~(bu|bv);
    t.sep[u]=(t.sep[u]|t.sep[v])&~(bu|bv);
    for(u16 m=alive&~(bu|bv);m;m&=m-1){int w=__builtin_ctz(m);
      if(t.a[w]&bv)t.a[w]=(t.a[w]&~bv)|bu;
      if(t.sep[w]&bv)t.sep[w]=(t.sep[w]&~bv)|bu;}
    if(rec(t,alive&~bv,mk))return true;
    cur.sep[v]|=bu;cur.sep[u]|=bv;
  }
  if(bd>=5&&(mk&~s.a[v])==0){
    if(PC(mk)<6 && rec(cur,alive,mk|(1<<v)))return true;}
  return false;
}
static bool hasK6(const u16*a,int n){
  S s;memset(&s,0,sizeof s);for(int i=0;i<n;i++)s.a[i]=a[i];
  u16 all=(1u<<n)-1,left=all;
  while(left){u16 c=left&-left,o=0;while(c!=o){o=c;for(u16 m=c;m;m&=m-1)c|=a[__builtin_ctz(m)];}
    left&=~c; if(rec(s,c,0))return true;}
  return false;
}
static bool biFree(const u16*a,int n){
  u16 b[16],all=(1u<<n)-1;for(int i=0;i<n;i++)b[i]=all&~a[i]&~(1u<<i);
  return !hasK6(a,n)&&!hasK6(b,n);
}
static int readg6(const char*s,u16*a){int n=s[0]-63;memset(a,0,32);int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((s[1+k/6]-63)>>(5-k%6)&1){a[i]|=1<<j;a[j]|=1<<i;}return n;}
static void writeg6(const u16*a,int n,char*o){int k=0;memset(o,0,32);o[0]=n+63;int L=(n*(n-1)/2+5)/6;for(int i=1;i<=L;i++)o[i]=63;for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if(a[i]>>j&1)o[1+k/6]+=1<<(5-k%6);o[L+1]=0;}
