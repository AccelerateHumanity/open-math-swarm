// Exhaustive: all almost TU matrices up to order N (up to signed row/column permutations), by inverse pivots; exact isomorph rejection (nauty) on B=2A^{-1}.
// For each one: find a hole, then recheck by independent code (all minors): L TU, LA = hole, |det LA| = 2.   usage: exact N seconds
#include "bb.h"
#define V Vec
#define M Mx
#include "atu.h"
#undef V
#undef M
int main(int c,char**v){int N=atoi(v[1]);double tl=c>2?atof(v[2]):1e9;auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 vector<Mx> cur;Mx A;A.n=2;A.a[0][0]=A.a[0][1]=A.a[1][0]=1;A.a[1][1]=-1;cur.push_back(A);Holes h;
 for(int n=3;n<=N;n++){std::set<vector<unsigned long>> seen;vector<Mx> nx;long done=0,bad=0,wrong=0;bool out=false;
  for(auto&C:cur){if(el()>tl){out=true;break;}done++;extend(C,[&](const Mx&A){Mx B;if(!inv2(A,B)){puts("inverse is not +-1/2");exit(1);}
    Mat b(n,0);for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(B.a[i][j]<0)b[i]|=1<<j;if(!seen.insert(canon(b,n)).second)return true;nx.push_back(A);
    if(!h.run(B,1)){bad++;printf("COUNTEREXAMPLE ");pr(A);return true;}
    vector<vector<int>> L(n,vector<int>(n)),LA(n,vector<int>(n,0));int s[13];s[0]=1;for(int i=1;i<n;i++)s[i]=s[i-1]*(h.fs[i]?1:-1); // row i of H = e_{p_i} +- e_{p_{i+1}}
    Mx HM;HM.n=n;bool ok=true;
    for(int i=0;i<n;i++){int a=h.first[i],d=h.first[(i+1)%n],e=i+1<n?h.fs[i+1]:h.fs[0];for(int j=0;j<n;j++)L[i][j]=(B.a[a][j]+(e?-1:1)*B.a[d][j])/2;
      for(int j=0;j<n;j++){for(int q=0;q<n;q++)LA[i][j]+=L[i][q]*A.a[q][j];int want=j==a?1:j==d?(e?-1:1):0;ok&=LA[i][j]==want;HM.a[i][j]=want;}}
    ok&=isTU(L,n)&&llabs(det(HM))==2;if(!ok){wrong++;pr(A);}return true;});}
  printf("order %d: classes %zu from %ld/%zu parents%s; without hole %ld; failed recheck %ld; %.0fs\n",n,nx.size(),done,cur.size(),out?" (time limit, incomplete)":"",bad,wrong,el());fflush(stdout);
  if(out)break;cur=nx;}}
