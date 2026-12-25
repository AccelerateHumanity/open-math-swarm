// Coefficients of pi_u * pibar_b * pi_v in the 0-Hecke monoid algebra of S_n
// (pi_s^2=pi_s, pibar_s=1-pi_s).  usage: hecke n [J]   J: u only longest elements of parabolics
#include <bits/stdc++.h>
using namespace std; int n;
int main(int c,char**a){n=atoi(a[1]);bool Jonly=c>2;vector<vector<int>>P;vector<int>p(n);iota(p.begin(),p.end(),0);
 map<vector<int>,int>id;do{id[p]=P.size();P.push_back(p);}while(next_permutation(p.begin(),p.end()));
 int N=P.size();vector<vector<int>>L(n-1,vector<int>(N));vector<int>len(N);
 for(int i=0;i<N;i++){for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)len[i]+=P[i][x]>P[i][y];
  for(int s=0;s<n-1;s++){auto q=P[i];for(auto&z:q)if(z==s)z=s+1;else if(z==s+1)z=s;L[s][i]=id[q];}}
 // left mult: s*x = L if longer else x
 vector<int> ord(N);iota(ord.begin(),ord.end(),0);stable_sort(ord.begin(),ord.end(),[&](int x,int y){return len[x]<len[y];});
 vector<int> par(N,-1),ps(N);for(int i=0;i<N;i++)for(int s=0;s<n-1;s++)if(len[L[s][i]]<len[i]){par[i]=L[s][i];ps[i]=s;}
 // is u longest in parabolic
 vector<int> us;for(int i=0;i<N;i++){if(!Jonly){us.push_back(i);continue;}
  // block-reversal
  bool ok=true;int x=0;while(x<n){int y=P[i][x];for(int k=x;k<=y&&ok;k++)if(y<x||P[i][k]!=x+y-k)ok=false;if(!ok)break;x=y+1;}if(ok)us.push_back(i);}
 vector<vector<int>> star(us.size(),vector<int>(N));
 for(size_t k=0;k<us.size();k++)for(int x=0;x<N;x++){int u=us[k];vector<int>w;while(par[u]>=0){w.push_back(ps[u]);u=par[u];}int y=x;for(int t=w.size()-1;t>=0;t--)if(len[L[w[t]][y]]>len[y])y=L[w[t]][y];star[k][x]=y;}
 map<int,long>hist;int shown=0;
 for(int v=0;v<N;v++){vector<vector<short>>V(N);
  for(int b:ord){V[b].assign(N,0);if(par[b]<0){V[b][v]=1;}else{auto&W=V[par[b]];int s=ps[b];for(int x=0;x<N;x++)if(W[x]){V[b][x]+=W[x];int y=len[L[s][x]]>len[x]?L[s][x]:x;V[b][y]-=W[x];}}
   vector<int>r(N),nz;for(int x=0;x<N;x++)if(V[b][x])nz.push_back(x);
   for(size_t k=0;k<us.size();k++){for(int x:nz)r[star[k][x]]+=V[b][x];
    for(int x:nz){int&y=r[star[k][x]];if(y){hist[y]++;if(abs(y)>1&&shown++<5){auto pr=[&](int i){for(int z:P[i])printf("%d",z+1);printf(" ");};printf("u,b,v,x= ");pr(us[k]);pr(b);pr(v);pr(star[k][x]);printf("coef %d\n",y);}y=0;}}}
  }}
 for(auto&[k,z]:hist)printf("%d: %ld\n",k,z);}
