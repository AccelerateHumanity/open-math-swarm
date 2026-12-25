// input: name k p / inverse map / k rows. finds for each class C a perfect matching D->E, E in DC; own Kuhn matching, re-verified
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef unsigned __int128 U;
u pw(u a,u e,u p){u r=1;for(;e;e>>=1,a=(U)a*a%p)if(e&1)r=(U)r*a%p;return r;}
int main(){string nm;int k;u p;ios::sync_with_stdio(0);
while(cin>>nm>>k>>p){vector<int>inv(k);for(auto&x:inv)cin>>x;vector<vector<u>>X(k,vector<u>(k)),T(k,vector<u>(k));
 for(auto&r:X)for(auto&x:r)cin>>x; bool sm=p<(1u<<26);
 // identity column: the one with all X equal to degree: found as class i with a_{i,i..}: column where sum chi(1)^2: use central element test
 int id=-1;for(int j=0;j<k&&id<0;j++){ // identity: sum_chi chi(j)chi(E^-1)=0 for all E!=j and inv[j]==j and chi(j)^2 >... test: chi(j)*chi(E)/chi(j) trivial
   }
 int idc;cin>>idc; 
 for(int j=0;j<k;j++)for(int i=0;i<k;i++)T[j][i]=X[i][j];
 vector<u>dg(k);for(int i=0;i<k;i++)dg[i]=pw(X[i][idc],p-2,p);
 vector<string>bad(k);int B=0;int maxdef=0;long edgesmin=LONG_MAX;
 #pragma omp parallel for schedule(dynamic) num_threads(3) reduction(+:B)
 for(int c=0;c<k;c++){vector<vector<char>>A(k,vector<char>(k));vector<u>w(k);
  vector<unsigned>a32(k);vector<vector<unsigned>>t32; 
  if(sm){t32.assign(k,vector<unsigned>(k));for(int e=0;e<k;e++)for(int i=0;i<k;i++)t32[e][i]=T[inv[e]][i];}
  for(int d=0;d<k;d++){for(int i=0;i<k;i++)w[i]=(U)((U)T[d][i]*T[c][i]%p)*dg[i]%p,a32[i]=w[i];
   for(int e=0;e<k;e++){ if(sm){u s=0;const unsigned*x=a32.data(),*y=t32[e].data();for(int i=0;i<k;i++)s+=(u)x[i]*y[i];A[d][e]=s%p!=0;}
    else{U s=0;const u*y=T[inv[e]].data();for(int i=0;i<k;i++){s+=(U)w[i]*y[i];if((i&7)==7)s%=p;}A[d][e]=(s%p)!=0;}}}
  // identity row must be exactly {c}
  int cnt=0;for(int e=0;e<k;e++)cnt+=A[idc][e];if(cnt!=1||!A[idc][c]){
#pragma omp critical
   cerr<<nm<<" sanity fail c="<<c<<"\n";}
  vector<int>mt(k,-1);int sz=0;vector<char>vis;
  function<bool(int)>go=[&](int d){for(int e=0;e<k;e++)if(A[d][e]&&!vis[e]){vis[e]=1;if(mt[e]<0||go(mt[e])){mt[e]=d;return true;}}return false;};
  for(int d=0;d<k;d++){vis.assign(k,0);sz+=go(d);}
  set<int>S;for(int e=0;e<k;e++)if(mt[e]>=0&&A[mt[e]][e])S.insert(mt[e]);
  if((int)S.size()<k)B++;}
 cout<<nm<<" k="<<k<<" p="<<p<<(B?" FAIL ":" ok ")<<B<<endl;}
}
