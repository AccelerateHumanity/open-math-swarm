// copied from the route B folder of the same project
// class BB: r x k sign matrices all of whose t-minors lie in {0,+-2^(t-1)}.
// rows are bitmasks (1 = entry -1). Hole search: signed cyclic order with half-differences TU.
#include <bits/stdc++.h>
extern "C" {
#include <nauty/nauty.h>
}
using namespace std; typedef vector<int> Mat; // rows bitmasks
// incremental minor table: det[rowsubset idx][colmask]
struct Minors{int k; vector<vector<vector<int>>> lev; // lev[d][rowmask]-> colmask array
  void init(int k_){k=k_;lev.assign(1,{});lev[0]={vector<int>(1<<k,0)};lev[0][0][0]=1;}
  // add row; bound: tu -> |minor|<=1 ; else |t-minor| in {0,2^(t-1)}
  bool add(const int*row,bool tu){auto&P=lev.back();int d=lev.size()-1;vector<vector<int>> N(1<<(d+1));
    for(int R=0;R<(1<<d);R++){int t=__builtin_popcount(R)+1;auto&p=P[R];vector<int> q(1<<k,0);if(t<=k)
      for(int c=0;c<(1<<k);c++)if(__builtin_popcount(c)==t){int s=0,sg=(t&1)?1:-1;for(int m=c;m;m&=m-1){int j=__builtin_ctz(m);if(row[j])s+=sg*row[j]*p[c&~(1<<j)];sg=-sg;}
        int a=abs(s);if(a&&(tu?a!=1:a!=(1<<(t-1))))return false;q[c]=s;}
      N[R|(1<<d)]=move(q);}
    for(int R=0;R<(1<<d);R++)N[R]=P[R];
    lev.push_back(move(N));return true;}
  void pop(){lev.pop_back();}
};
static bool isTU(const vector<vector<int>>&L,int k){Minors m;m.init(k);for(auto&r:L)if(!m.add(r.data(),true))return false;return true;}
static void srow(int b,int k,int*o){for(int j=0;j<k;j++)o[j]=(b>>j&1)?-1:1;}
static bool inBB(const Mat&B,int k){Minors m;m.init(k);int o[16];for(int b:B){srow(b,k,o);if(!m.add(o,false))return false;}return true;}
static inline void adde(::graph*g,int a,int b,int m){g[m*a+(b>>6)]|=bit[b&63];g[m*b+(a>>6)]|=bit[a&63];}
static vector<unsigned long> canon(const Mat&B,int k){int r=B.size(),n=2*r+2*k,m=SETWORDSNEEDED(n);
  static DEFAULTOPTIONS_GRAPH(opt);opt.getcanon=TRUE;opt.defaultptn=FALSE;statsblk st;
  vector<::graph> g(m*n),cg(m*n);vector<int> lab(n),ptn(n),orb(n);std::fill(g.begin(),g.end(),0);
  for(int i=0;i<r;i++)adde(g.data(),2*i,2*i+1,m);for(int j=0;j<k;j++)adde(g.data(),2*r+2*j,2*r+2*j+1,m);
  for(int i=0;i<r;i++)for(int j=0;j<k;j++)for(int s=0;s<2;s++)adde(g.data(),2*i+s,2*r+2*j+(s^(B[i]>>j&1)),m);
  for(int i=0;i<n;i++){lab[i]=i;ptn[i]=1;}ptn[2*r-1]=0;ptn[n-1]=0;
  densenauty(g.data(),lab.data(),ptn.data(),orb.data(),&opt,&st,m,n,cg.data());return vector<unsigned long>(cg.begin(),cg.end());}
struct Cyc{int r,k;Mat B;Minors M;vector<int> p,s;vector<pair<vector<int>,vector<int>>> sols;long lim;
  void rowL(int a,int sa,int b,int sb,int*o){for(int j=0;j<k;j++)o[j]=(sa*((B[a]>>j&1)?-1:1)-sb*((B[b]>>j&1)?-1:1))/2;}
  bool rec(int used){int o[16];int d=p.size();
    if(d==r){if(r>2&&p[1]>p[r-1])return false;rowL(p[r-1],s[r-1],p[0],-s[0],o);if(M.add(o,true)){M.pop();sols.push_back({p,s});if((long)sols.size()>=lim)return true;}return false;}
    for(int j=0;j<r;j++)if(!(used>>j&1))for(int t=1;t>=-1;t-=2){rowL(p[d-1],s[d-1],j,t,o);if(M.add(o,true)){p.push_back(j);s.push_back(t);bool q=rec(used|1<<j);p.pop_back();s.pop_back();M.pop();if(q)return true;}}
    return false;}
  long run(const Mat&B_,int k_,long L){B=B_;k=k_;r=B.size();lim=L;sols.clear();p={0};s={1};M.init(k);rec(1);return sols.size();}
};
static bool check(const Mat&B,int k,const vector<int>&p,const vector<int>&s){int r=B.size();vector<vector<int>> L;for(int i=0;i<r;i++){int a=p[i],b=p[(i+1)%r],sb=i+1<r?s[i+1]:-s[0];vector<int> o(k);for(int j=0;j<k;j++)o[j]=(s[i]*((B[a]>>j&1)?-1:1)-sb*((B[b]>>j&1)?-1:1))/2;L.push_back(o);}return isTU(L,k);}
