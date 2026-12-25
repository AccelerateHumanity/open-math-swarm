// Exhaustive check: no two n-vertex caterpillars with r nonleaf vertices have the same m-deck.
// usage: brute n rlo rhi [m] ; default m = floor(n/2)+1.   A caterpillar = sequence e_1..e_r >= 0, sum e = n-r-2,
// e_i = d(v_i)-2, up to reversal.  Every number compared below is a function of the m-deck
// (counts of connected induced subgraphs with <= m vertices, combined with fixed 64-bit coefficients
// mod 2^64), so different values prove different decks (no probabilistic step).
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u64;
int n,m,r,S; u64 C[70][70]; vector<vector<vector<u64>>> T; // T[j][a][b]
u64 Z[70][70],W[70][70],ST[70];
int e[70]; u64 total; vector<u64> H; vector<u64> dups; int pass; int part,parts;
struct Rec{u64 h2; vector<char> s;}; vector<Rec> rec; vector<u64> rech;
static u64 mix(u64 x){x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}
// full signature: weighted count of all connected induced subgraphs with <= m vertices
u64 full(){ u64 f=0; for(int i=0;i<r;i++) for(int k=0;k<=e[i]+2&&k+1<=m;k++) f+=C[e[i]+2][k]*ST[k];
  vector<u64> P(m+1),Q(m+1);
  for(int o=0;o<2;o++){ for(int i=0;i<r;i++){ fill(P.begin(),P.end(),0);
     for(int k=1;k<=e[i]+1&&1+k<=m;k++)P[1+k]=C[e[i]+1][k]*Z[0][k];
     for(int j=i+1;j<r&&(j-i)+3<=m;j++){ int p=j-i;
       for(int k=1;k<=e[j]+1;k++)for(int s=0;s+1+k<=m;s++) f+=P[s]*C[e[j]+1][k]*W[p][k];
       fill(Q.begin(),Q.end(),0);
       for(int k=0;k<=e[j];k++)for(int s=0;s+1+k<=m;s++) Q[s+1+k]+=P[s]*C[e[j]][k]*Z[p][k];
       swap(P,Q);} }
     reverse(e,e+r);} return f;}
void leaf(u64 h){ // canonical under reversal
  for(int i=0,j=r-1;i<j;i++,j--){ if(e[i]<e[j])return; if(e[i]>e[j])break; }
  if(parts>1&&(int)((h>>40)%parts)!=part) return;
  if(pass==0){H.push_back(h);total++;}
  else if(binary_search(dups.begin(),dups.end(),h)){ rec.push_back({full(),vector<char>(e,e+r)}); rech.push_back(h);} }
void rec_(int k,int left,u64 h){ if(k==r-1){ e[k]=left; for(int i=0;i<k;i++)h+=T[k-i][e[i]][left]; leaf(h);return;}
  for(int v=0;v<=left;v++){ e[k]=v; u64 g=h; for(int i=0;i<k;i++)g+=T[k-i][e[i]][v]; rec_(k+1,left-v,g);} }
int main(int c,char**v){ n=atoi(v[1]);int lo=atoi(v[2]),hi=atoi(v[3]); m=c>4?atoi(v[4]):n/2+1; u64 maxmem=c>5?atoll(v[5]):60000000;
 for(int i=0;i<70;i++){C[i][0]=1;for(int j=1;j<70;j++)C[i][j]=i?C[i-1][j-1]+C[i-1][j]:0;}
 u64 sd=12345; for(int i=0;i<70;i++){ST[i]=mix(sd++);for(int j=0;j<70;j++){Z[i][j]=mix(sd++)|1;W[i][j]=mix(sd++)|1;}}
 u64 grand=0,coll=0,s1=0; for(r=max(1,lo);r<=min(hi,n-2);r++){ S=n-r-2;
  T.assign(r,vector<vector<u64>>(S+1,vector<u64>(S+1,0)));
  for(int j=1;j<r;j++){int cap=m-3-j; vector<vector<u64>>R(S+2,vector<u64>(S+2,0)); for(int p=0;p<=S;p++)for(int q=p;q<=S;q++)R[p][q]=R[q][p]=mix(sd++);
   for(int a=0;a<=S;a++)for(int b=0;b<=S;b++)for(int p=0;p<=a;p++)for(int q=0;q<=b&&p+q<=cap;q++)T[j][a][b]+=C[a+1][p+1]*C[b+1][q+1]*R[p][q];}
  long double est=1; for(int i=1;i<=S;i++)est=est*(r-1+i)/i; est/=2; parts=(int)(est/maxmem)+1; total=0; u64 cr=0,sr=0;
  for(part=0;part<parts;part++){ H.clear();dups.clear();rec.clear();rech.clear(); pass=0; rec_(0,S,0); sort(H.begin(),H.end());
   for(size_t i=1;i<H.size();i++)if(H[i]==H[i-1]&&(dups.empty()||dups.back()!=H[i]))dups.push_back(H[i]);
   vector<u64>().swap(H); if(dups.empty())continue; pass=1; rec_(0,S,0); sr+=rec.size();
   vector<int> id(rec.size()); iota(id.begin(),id.end(),0); sort(id.begin(),id.end(),[&](int a,int b){return make_pair(rech[a],rec[a].h2)<make_pair(rech[b],rec[b].h2);});
   for(size_t i=1;i<id.size();i++)if(rech[id[i]]==rech[id[i-1]]&&rec[id[i]].h2==rec[id[i-1]].h2){cr++; if(coll+cr<=4){printf("COLLISION n=%d m=%d r=%d :",n,m,r);for(char x:rec[id[i-1]].s)printf(" %d",x);printf(" |");for(char x:rec[id[i]].s)printf(" %d",x);puts("");}} }
  grand+=total;coll+=cr;s1+=sr; if(hi<n-2||n>=30){printf(" n=%d r=%d S=%d caterpillars=%llu stage1dups=%llu collisions=%llu\n",n,r,S,(unsigned long long)total,(unsigned long long)sr,(unsigned long long)cr);fflush(stdout);} }
 printf("n=%d m=%d r=%d..%d caterpillars=%llu stage1dups=%llu COLLISIONS=%llu\n",n,m,lo,min(hi,n-2),(unsigned long long)grand,(unsigned long long)s1,(unsigned long long)coll);}
