// Duality: complement of F (n vertices) is generically (n-1-r)-rigid  iff
// the products a_i a_j (ij in E(F)) are linearly independent in Sym^2(K^r) for generic a_1..a_n in K^r.
#pragma once
#include <bits/stdc++.h>
typedef unsigned long long u64; typedef unsigned u32; using namespace std;
const u64 P=2147483647ULL;
static u64 pw(u64 a,u64 e){u64 r=1;a%=P;while(e){if(e&1)r=r*a%P;a=a*a%P;e>>=1;}return r;}
struct Tab{int n,r,m;vector<vector<vector<u32>>> t;
 Tab(int n,int r,mt19937_64&g):n(n),r(r),m(r*(r+1)/2){vector<vector<u64>>a(n,vector<u64>(r));for(auto&v:a)for(auto&x:v)x=g()%P;
  t.assign(n,vector<vector<u32>>(n));for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){auto&w=t[i][j];for(int x=0;x<r;x++)for(int y=x;y<r;y++)w.push_back(x==y?a[i][x]*a[j][x]%P:(a[i][x]*a[j][y]+a[i][y]*a[j][x])%P);t[j][i]=w;}}
 int rank(const vector<pair<int,int>>&E){static thread_local vector<vector<u64>>M;int e=E.size();M.resize(e);
  for(int k=0;k<e;k++){auto&w=t[E[k].first][E[k].second];M[k].assign(w.begin(),w.end());}
  int rk=0;vector<char>used(m,0);
  for(int k=0;k<e;k++){int c=-1;for(int x=0;x<m;x++){M[k][x]%=P;if(c<0&&M[k][x])c=x;}
   if(c<0)continue;rk++;u64 iv=pw(M[k][c],P-2);
   #pragma GCC ivdep
   for(int x=c;x<m;x++)M[k][x]=M[k][x]*iv%P;
   for(int q=k+1;q<e;q++){u64 f=M[q][c]%P;if(!f)continue;f=P-f;u64*A=M[q].data();u64*B=M[k].data();
     for(int x=c;x<m;x++){u64 z=A[x]+f*B[x];A[x]=(z&P)+(z>>31);} } }
  return rk;}
};
static int rmin(int e){int r=0;while(r*(r+1)/2<e)r++;return r;}
