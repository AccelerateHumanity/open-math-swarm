// Independent DP: max leaves L of a C6-free Halin graph on n vertices. Bit i = path of length i (0..5).
#include <bits/stdc++.h>
using namespace std; typedef unsigned u;
const u M=63; const int N=45;
u sum(u a,u b,int k){u r=0;for(int i=0;i<6;i++)if(a>>i&1)r|=b<<i;return (r<<k);}
bool has6(u a,u b,int k){return sum(a,b,k)>>6&1;}
struct P{u va,vb,av,ab;int d;}; struct S{u xc,xd,cd;};
map<array<u,5>,int> pi;vector<P> ps;vector<array<short,N+1>> pl;
map<array<u,3>,int> si;vector<S> ss;vector<array<short,N+1>> sl;
int gp(P p){auto k=array<u,5>{p.va,p.vb,p.av,p.ab,(u)p.d};auto it=pi.find(k);if(it!=pi.end())return it->second;pi[k]=ps.size();ps.push_back(p);array<short,N+1>z;z.fill(-1);pl.push_back(z);return ps.size()-1;}
int gs(S s){auto k=array<u,3>{s.xc,s.xd,s.cd};auto it=si.find(k);if(it!=si.end())return it->second;si[k]=ss.size();ss.push_back(s);array<short,N+1>z;z.fill(-1);sl.push_back(z);return ss.size()-1;}
int main(){sl.reserve(5000);sl[gs({1,1,1})][1]=1;unordered_map<long long,int> tr;
 for(int n=2;n<=N;n++){
  size_t s0=ss.size(),p0=ps.size();
  for(size_t j=0;j<s0;j++)if(sl[j][n-1]>=0){S s=ss[j];int L=sl[j][n-1];int q=gp({(s.xc<<1)&M,(s.xd<<1)&M,s.cd,s.cd,1});pl[q][n]=max<int>(pl[q][n],L);}
  for(size_t i=0;i<p0;i++)for(int m=2;m<n;m++)if(pl[i][m]>=0)for(size_t j=0;j<s0;j++)if(sl[j][n-m]>=0){
   long long key=(long long)i*100000+j;auto it=tr.find(key);int q;
   if(it==tr.end()){P p=ps[i];S s=ss[j];
     if(has6(s.xc,p.vb,2))q=-1;else{
      P r;r.va=(p.va|sum(s.xc,p.av,2))&M;r.vb=((s.xd<<1)|sum(p.vb,s.cd,1))&M;r.av=sum(p.av,s.cd,1)&M;r.ab=(sum(p.ab,s.cd,1)|sum(p.va,s.xd,1))&M;r.d=min(3,p.d+1);q=gp(r);}
     tr[key]=q;}else q=it->second;
   if(q>=0)pl[q][n]=max<int>(pl[q][n],pl[i][m]+sl[j][n-m]);}
  int best=-1;
  for(size_t i=0;i<ps.size();i++)if(pl[i][n]>=0){P p=ps[i];
   if(p.d>=2){int k=gs({p.va,p.vb,p.ab});sl[k][n]=max(sl[k][n],pl[i][n]);}
   if(p.d>=3&&!(p.ab>>5&1))best=max<int>(best,pl[i][n]);}
  if(best<0)printf("n=%d none\n",n);else printf("n=%d e=%d %s\n",n,n-1+best,5*(n-1+best)>8*(n-1)?"VIOLATES":"ok");fflush(stdout);
 }
 // all n at once: value w = max(3L-2n) of a state; new states cannot appear at the fixed point
 {const int I=-1000000;vector<int> vs(1,1),vp;bool ch=true;int it=0,best=I;
  while(ch){ch=false;if(++it>5000){puts("no fixed point");break;}
   vs.resize(ss.size(),I);vp.resize(ps.size(),I);
   auto up=[&](vector<int>&v,size_t k,int x){if(k>=v.size())v.resize(k+1,I);if(x>v[k]){v[k]=x;ch=true;}};
   for(size_t j=0;j<ss.size();j++){if(j>=vs.size()||vs[j]==I)continue;S s=ss[j];int q=gp({(s.xc<<1)&M,(s.xd<<1)&M,s.cd,s.cd,1});up(vp,q,vs[j]-2);}
   for(size_t i=0;i<ps.size();i++){if(i>=vp.size()||vp[i]==I)continue;
    for(size_t j=0;j<ss.size();j++){if(j>=vs.size()||vs[j]==I)continue;P p=ps[i];S s=ss[j];if(has6(s.xc,p.vb,2))continue;
      P r;r.va=(p.va|sum(s.xc,p.av,2))&M;r.vb=((s.xd<<1)|sum(p.vb,s.cd,1))&M;r.av=sum(p.av,s.cd,1)&M;r.ab=(sum(p.ab,s.cd,1)|sum(p.va,s.xd,1))&M;r.d=min(3,p.d+1);up(vp,gp(r),vp[i]+vs[j]);}
    P p=ps[i];if(p.d>=2)up(vs,gs({p.va,p.vb,p.ab}),vp[i]);
    if(p.d>=3&&!(p.ab>>5&1))best=max(best,vp[i]);}}
  printf("fixed point after %d rounds: max(3L-2n) over closed graphs = %d, so e <= (5n-3+%d)/3\n",it,best,best);}
 printf("states %zu partial %zu\n",ss.size(),ps.size());}
