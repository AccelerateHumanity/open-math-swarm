// Exhaustive check of B_{k,h}(q) for a finite Weyl group given by type and rank.
// usage: scan TYPE RANK [brief]    TYPE in A B C D E F G
// Root system generated from the Cartan matrix; every w is visited once (depth-first, sw is a
// child of w iff s is the least left descent of sw).  Phi(sw) = {alpha_s} u s(Phi(w)) if l(sw)>l(w).
// k = 3..H+1 (H the largest height) and h = 1..k covers every k>=3, h>=1.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned __int128 M;
int n,N,H; vector<vector<int>> C, R; M tab[10][15][256]; int nb;
vector<int> K,Hh; vector<M> mask; vector<vector<u64>> cnt; u64 total=0;
static inline int pc(M x){return __builtin_popcountll((u64)x)+__builtin_popcountll((u64)(x>>64));}
void visit(M m){ total++; for(size_t t=0;t<mask.size();t++) cnt[t][pc(m&mask[t])]++;
  for(int s=0;s<n;s++) if(!((m>>s)&1)){ M r=(M)1<<s; for(int b=0;b<nb;b++) r|=tab[s][b][(unsigned)(m>>(8*b))&255];
    if((r&(((M)1<<s)-1))==0) visit(r);} }
int main(int c,char**v){ char T=v[1][0]; n=atoi(v[2]); C.assign(n,vector<int>(n,0));
  // C[i][j]=<alpha_i, alpha_j^vee>
  auto e=[&](int i,int j,int a=-1,int b=-1){C[i][j]=a;C[j][i]=b;};
  for(int i=0;i<n;i++)C[i][i]=2;
  if(T=='D'){for(int i=0;i+2<n;i++)e(i,i+1);e(n-3,n-1);}
  else if(T=='E'){e(0,2);e(2,3);e(1,3);for(int i=3;i+1<n;i++)e(i,i+1);}
  else for(int i=0;i+1<n;i++)e(i,i+1);
  if(T=='B')e(n-2,n-1,-2,-1); // last simple root short
  if(T=='C')e(n-2,n-1,-1,-2); // last simple root long
  if(T=='F')e(1,2,-2,-1); if(T=='G')e(0,1,-1,-3);
  map<vector<int>,int> id; for(int i=0;i<n;i++){vector<int>r(n,0);r[i]=1;id[r]=i;R.push_back(r);}
  auto refl=[&](int s,vector<int> r){int p=0;for(int i=0;i<n;i++)p+=r[i]*C[i][s];r[s]-=p;return r;};
  for(size_t q=0;q<R.size();q++)for(int s=0;s<n;s++)if((int)q!=s){auto r=refl(s,R[q]);if(!id.count(r)){id[r]=R.size();R.push_back(r);}}
  N=R.size(); vector<int> ht(N); for(int i=0;i<N;i++){ht[i]=accumulate(R[i].begin(),R[i].end(),0);H=max(H,ht[i]);for(int x:R[i])assert(x>=0);}
  assert(N<=120); nb=(N+7)/8;
  for(int s=0;s<n;s++)for(int b=0;b<nb;b++)for(int x=0;x<256;x++){M m=0;for(int i=0;i<8;i++)if(x>>i&1&&8*b+i<N&&8*b+i!=s)m|=(M)1<<id[refl(s,R[8*b+i])];tab[s][b][x]=m;}
  for(int k=3;k<=H+1;k++)for(int h=1;h<=k;h++){M m=0;for(int i=0;i<N;i++)if((ht[i]-h)%k==0)m|=(M)1<<i;if(m){K.push_back(k);Hh.push_back(h);mask.push_back(m);cnt.push_back(vector<u64>(N+1,0));}}
  if(T=='F'||T=='G'||c<4){} visit(0);
  printf("%c%d |W|=%llu positive roots=%d max height=%d classes=%zu\n",T,n,total,N,H,mask.size()); int bad=0;
  for(size_t t=0;t<mask.size();t++){int d=pc(mask[t]);auto&a=cnt[t];bool down=false,ok=true;for(int i=0;i<d;i++){if(a[i+1]<a[i])down=true;if(a[i+1]>a[i]&&down)ok=false;assert(a[i]==a[d-i]);}
    if(!ok){bad++;printf("  FAIL k=%d%s h=%d:",K[t],K[t]==H+1?"+":"",Hh[t]);for(int i=0;i<=d;i++)printf(" %llu",a[i]);puts("");}}
  printf("  non-unimodal classes: %d\n",bad);}
