// Exhaustive search: can the 252 5-subsets of [10] be covered by K maximal 3-intersecting families?
// Greedy-ordered covers (marginals non-increasing), level by level, up to S10 x complement.
#include <bits/stdc++.h>
#define MAXN 320
extern "C"{
#include <nauty/nauty.h>
}
using namespace std; typedef array<uint64_t,4> B;
static vector<int>S; static int Id[1024];
static inline int pc(const B&a){return __builtin_popcountll(a[0])+__builtin_popcountll(a[1])+__builtin_popcountll(a[2])+__builtin_popcountll(a[3]);}
static inline int pand(const B&a,const B&b){return __builtin_popcountll(a[0]&b[0])+__builtin_popcountll(a[1]&b[1])+__builtin_popcountll(a[2]&b[2])+__builtin_popcountll(a[3]&b[3]);}
static B Ad[252]; static vector<vector<B>> F(27);
static bool nz(const B&a){return a[0]|a[1]|a[2]|a[3];}
static B band(const B&a,const B&b){return{a[0]&b[0],a[1]&b[1],a[2]&b[2],a[3]&b[3]};}
template<class G>static void each(const B&a,G g){for(int w=0;w<4;w++)for(uint64_t x=a[w];x;x&=x-1)g(w*64+__builtin_ctzll(x));}
static void bk(B R,B P,B X){if(!nz(P)){if(!nz(X))F[pc(R)].push_back(R);return;}
 int bp=-1,bv=-1;auto f=[&](int v){int c=pand(P,Ad[v]);if(c>bp){bp=c;bv=v;}};each(P,f);each(X,f);
 B C;for(int w=0;w<4;w++)C[w]=P[w]&~Ad[bv][w];
 each(C,[&](int v){B R2=R;R2[v/64]|=1ull<<v%64;bk(R2,band(P,Ad[v]),band(X,Ad[v]));P[v/64]&=~(1ull<<v%64);X[v/64]|=1ull<<v%64;});}
static B canon(const B&c){ typedef setword set; static graph g[MAXN*MAXM],h[MAXN*MAXM];static int lab[MAXN],ptn[MAXN],orb[MAXN];static DEFAULTOPTIONS_GRAPH(op);statsblk st;
 vector<int>L;each(c,[&](int v){L.push_back(v);});int n=22+L.size(),m=SETWORDSNEEDED(n);EMPTYGRAPH(g,m,n);
 for(int i=0;i<10;i++){ADDONEEDGE(g,2+i,12+i,m);ADDONEEDGE(g,0,2+i,m);ADDONEEDGE(g,1,12+i,m);}
 for(size_t j=0;j<L.size();j++)for(int i=0;i<10;i++)ADDONEEDGE(g,22+j,(S[L[j]]>>i&1)?2+i:12+i,m);
 for(int i=0;i<n;i++){lab[i]=i;ptn[i]=1;}ptn[1]=0;ptn[21]=0;ptn[n-1]=0;op.getcanon=TRUE;op.defaultptn=FALSE;
 densenauty(g,lab,ptn,orb,&op,&st,m,n,h);
 int side=lab[0],p[10],q=0;for(int i=2;i<22;i++){int l=lab[i]-2;if(l/10==side)p[l%10]=q++;}
 B r{};for(int v:L){int M=0;for(int i=0;i<10;i++)if((S[v]>>i&1)!=side)M|=1<<p[i];int x=Id[M];r[x/64]|=1ull<<x%64;}return r;}
struct HH{size_t operator()(const B&b)const{return b[0]*0x9E3779B97F4A7C15ull^(b[1]*0xC2B2AE3D27D4EB4Full>>7)^b[2]*0x165667B19E3779F9ull^(b[3]<<13);}};
int main(int c,char**a){int K=atoi(a[1]);for(int m=0;m<1024;m++)if(__builtin_popcount(m)==5){Id[m]=S.size();S.push_back(m);}
 for(int i=0;i<252;i++){Ad[i]=B{};for(int j=0;j<252;j++)if(i!=j&&__builtin_popcount(S[i]&S[j])>=3)Ad[i][j/64]|=1ull<<j%64;}
 B all{};for(int i=0;i<252;i++)all[i/64]|=1ull<<i%64;bk(B{},all,B{});
 for(int s=0;s<27;s++)if(F[s].size())printf("size %d: %zu\n",s,F[s].size());
 unordered_map<B,int,HH>cur;cur[B{}]=26;auto t0=chrono::steady_clock::now();
 for(int k=K;k>=1;k--){unordered_map<B,int,HH>nx;map<int,long>hist;long gen=0;
  for(auto&e:cur){B U;for(int w=0;w<4;w++)U[w]=all[w]&~e.first[w];int u=pc(U),need=(u+k-1)/k;if(need>e.second)continue;
   unordered_map<B,int,HH>loc;
   for(int s=26;s>=need;s--)for(auto&f:F[s]){int m=pand(U,f);if(m<need||m>e.second)continue;gen++;
     if(k==1){printf("COVER FOUND with %d\n",K);return 0;}
     B n;for(int w=0;w<4;w++)n[w]=e.first[w]|f[w];auto&z=loc[n];z=max(z,m);}
   for(auto&n:loc){int un=252-pc(n.first);if(un>(k-1)*n.second)continue;B q=canon(n.first);auto&z=nx[q];z=max(z,n.second);}}
  for(auto&n:nx)hist[pc(n.first)]++;
  printf("K=%d level %d: states %zu generated %ld covered %d..%d time %.1f\n",K,K-k+1,nx.size(),gen,hist.empty()?0:hist.begin()->first,hist.empty()?0:hist.rbegin()->first,chrono::duration<double>(chrono::steady_clock::now()-t0).count());fflush(stdout);
  cur.swap(nx);if(cur.empty()){printf("NO COVER with %d families\n",K);return 0;}}
}
