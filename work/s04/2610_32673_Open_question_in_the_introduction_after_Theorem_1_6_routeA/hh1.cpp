// Structure constants of HH^1(F_p S_n) in the centraliser basis.
// usage: hh1 n p shard nshards  -> prints "k i j v" (coefficient of basis k in D_i o D_j, only this shard's y's)
// D_{l,phi}(g) g^-1 = sum_{y of cycle type l} c(g,y) y ; rotation cocycle c = sum over m-cycles C of y of
// the offset (from min C) of the argmin of g^-1 on C ; sign cocycle = parity of reordering of m-cycles.
#include <bits/stdc++.h>
using namespace std; typedef unsigned char u8;
int n,p; vector<vector<int>> P; map<vector<int>,int> id;
void parts(int r,int m,vector<int>&c){ if(!r){id[c]=P.size();P.push_back(c);return;} for(int k=min(r,m);k;k--){c.push_back(k);parts(r-k,k,c);c.pop_back();}}
struct B{int l,m,t;}; vector<B> bas; vector<vector<int>> bl; // bl[l]=basis indices
unordered_map<unsigned long long,int> tid; 
int cntkey(const u8*cnt){unsigned long long k=0;for(int i=1;i<=n;i++)k=k*17+cnt[i];auto it=tid.find(k);return it->second;}
struct Cyc{int l;int nc;u8 len[16],st[17],el[16];};
inline void cyc(const u8*y,Cyc&c){unsigned s=0;int q=0;c.nc=0;u8 cnt[17]={0};for(int i=0;i<n;i++)if(!(s>>i&1)){int j=i,a=q;do{c.el[q++]=j;s|=1u<<j;j=y[j];}while(j!=i);c.st[c.nc]=a;c.len[c.nc++]=q-a;cnt[q-a]++;}c.l=cntkey(cnt);}
// values c(g,y) for all homs of type l, gi=g^-1
inline bool vals(const Cyc&c,const u8*gi,int*out){int rot[17]={0},sg[17]={0};u8 mn[16];
 for(int a=0;a<c.nc;a++){int L=c.len[a],b=0;const u8*e=c.el+c.st[a];for(int v=1;v<L;v++)if(gi[e[v]]<gi[e[b]])b=v;mn[a]=gi[e[b]];rot[L]+=b;}
 if(p==2)for(int a=0;a<c.nc;a++)for(int b=0;b<a;b++)if(c.len[a]==c.len[b]&&mn[a]<mn[b])sg[c.len[a]]^=1;
 bool nz=false;auto&v=bl[c.l];for(size_t i=0;i<v.size();i++){auto&b=bas[v[i]];out[i]=b.t?sg[b.m]:rot[b.m]%p;nz|=out[i];}return nz;}
int main(int c,char**v){n=atoi(v[1]);p=atoi(v[2]);int sh=atoi(v[3]),ns=atoi(v[4]);vector<int>t;parts(n,n,t);bl.resize(P.size());
 for(size_t l=0;l<P.size();l++){u8 cnt[17]={0};for(int x:P[l])cnt[x]++;unsigned long long k=0;for(int i=1;i<=n;i++)k=k*17+cnt[i];tid[k]=l;
  for(int m=n;m;m--)if(cnt[m]){if(m%p==0){bl[l].push_back(bas.size());bas.push_back({(int)l,m,0});}if(p==2&&cnt[m]>1){bl[l].push_back(bas.size());bas.push_back({(int)l,m,1});}}}
 int N=bas.size();
 if(sh==0){printf("N %d\n",N);for(auto&b:bas){printf("B");for(int x:P[b.l])printf(" %d",x);printf(" | %d %c\n",b.m,b.t?'s':'r');}}
 // representatives and dual elements
 struct K{u8 x[16],h[16],hi[16];};vector<K> ks(N);
 for(int k=0;k<N;k++){auto&b=bas[k];auto&l=P[b.l];int s=0;int f=-1,f2=-1;for(int L:l){if(L==b.m){if(f<0)f=s;else if(f2<0)f2=s;}for(int i=0;i<L;i++)ks[k].x[s+i]=s+(i+1)%L;s+=L;}
  for(int i=0;i<n;i++)ks[k].h[i]=i;if(b.t)for(int i=0;i<b.m;i++){ks[k].h[f+i]=f2+i;ks[k].h[f2+i]=f+i;}else for(int i=0;i<b.m;i++)ks[k].h[f+i]=f+(i+1)%b.m;
  for(int i=0;i<n;i++)ks[k].hi[ks[k].h[i]]=i;
  Cyc cy;cyc(ks[k].x,cy);int o[40];vals(cy,ks[k].hi,o);for(size_t i=0;i<bl[b.l].size();i++)if((o[i]!=0)!=(bl[b.l][i]==k)){fprintf(stderr,"dual fail\n");return 1;}
 }
 vector<vector<long long>> S(N,vector<long long>((size_t)N*N,0));
 // enumerate y: first two images fixed by shard
 int cnt=0;for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(a!=b){if(cnt++%ns!=sh)continue;
  vector<u8>r;for(int i=0;i<n;i++)if(i!=a&&i!=b)r.push_back(i);u8 y[16],yi[16];y[0]=a;y[1]=b;
  do{for(int i=2;i<n;i++)y[i]=r[i-2];for(int i=0;i<n;i++)yi[y[i]]=i;Cyc cy;cyc(y,cy);if(bl[cy.l].empty())continue;int o[40],q[40];
   int px=-1;Cyc cz;for(int k=0;k<N;k++){auto&K_=ks[k];
    if(!vals(cy,K_.hi,o))continue;
    if(px!=bas[k].l){u8 z[16];for(int i=0;i<n;i++)z[y[i]]=K_.x[i];cyc(z,cz);px=bas[k].l;}
    if(bl[cz.l].empty())continue;
    u8 g[16];for(int i=0;i<n;i++)g[i]=K_.hi[yi[i]]; // (y h)^-1 = h^-1 y^-1
    if(!vals(cz,g,q))continue;
    auto&J=bl[cy.l];auto&I=bl[cz.l];for(size_t j=0;j<J.size();j++)if(o[j])for(size_t i=0;i<I.size();i++)if(q[i])S[k][(size_t)I[i]*N+J[j]]+=o[j]*q[i];
   }}while(next_permutation(r.begin(),r.end()));}
 for(int k=0;k<N;k++)for(int i=0;i<N;i++)for(int j=0;j<N;j++){int w=S[k][(size_t)i*N+j]%p;if(w)printf("%d %d %d %d\n",k,i,j,w);}
}
