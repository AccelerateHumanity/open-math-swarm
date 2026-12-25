// Destop distribution on Av_n(pattern) for all 24 patterns, n<=NMAX. Build perms left to right as relative order (insert new last value), prune.
#include <bits/stdc++.h>
using namespace std; int n; int pt[4]; vector<long long> C;
int p[16];
bool bad(int k){ // occurrence of the pattern using p[k-1] as the last letter
 int d=k-1; for(int a=0;a<d;a++){ if((p[a]<p[d])!=(pt[0]<pt[3]))continue;
  for(int b=a+1;b<d;b++){ if((p[b]<p[d])!=(pt[1]<pt[3])||(p[a]<p[b])!=(pt[0]<pt[1]))continue;
   for(int c=b+1;c<d;c++) if((p[c]<p[d])==(pt[2]<pt[3])&&(p[a]<p[c])==(pt[0]<pt[2])&&(p[b]<p[c])==(pt[1]<pt[2])) return true;}}
 return false;}
void rec(int k,int used,int dt){ if(k==n){C[dt]++;return;}
 for(int v=0;v<n;v++) if(!(used>>v&1)){p[k]=v; if(k>=3&&bad(k+1))continue; rec(k+1,used|1<<v,(k&&p[k-1]>v)?dt|1<<p[k-1]:dt);}}
int main(int c,char**v){int N=atoi(v[1]); map<string,vector<vector<long long>>> S; 
 int q[4]={1,2,3,4}; do{copy(q,q+4,pt);string s;for(int x:q)s+=char('0'+x);
  for(n=4;n<=N;n++){C.assign(1<<n,0);rec(0,0,0);S[s].push_back(C);}}while(next_permutation(q,q+4));
 for(int m=4;m<=N;m++){map<vector<vector<long long>>,vector<string>>K; for(auto&[s,x]:S)K[{x.begin(),x.begin()+m-3}].push_back(s);
  printf("n<=%d:",m);for(auto&[x,l]:K)if(l.size()>1){printf(" {");for(auto&s:l)printf("%s ",s.c_str());printf("}");}puts("");}}
