// Independent recheck: for all n<=N count 2314- and 3124-avoiders by type word (M/U/D per value),
// and all four patterns by Destop, straight from the definitions; dump type-word counts for n<=9.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
bool has(const V&w,const V&p){int n=w.size();for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){if((w[a]<w[b])!=(p[0]<p[1]))continue;
 for(int c=b+1;c<n;c++){if((w[a]<w[c])!=(p[0]<p[2])||(w[b]<w[c])!=(p[1]<p[2]))continue;for(int d=c+1;d<n;d++)
 if((w[a]<w[d])==(p[0]<p[3])&&(w[b]<w[d])==(p[1]<p[3])&&(w[c]<w[d])==(p[2]<p[3]))return true;}}return false;}
int main(int c,char**v){int N=atoi(v[1]);V P[4]={{2,3,1,4},{3,1,2,4},{2,4,3,1},{3,2,4,1}};vector<V>L[4];for(auto&l:L)l={{}};
 for(int n=1;n<=N;n++){map<string,long>T[4];map<int,long>S[4];size_t sz[4];
  for(int k=0;k<4;k++){vector<V>M;for(auto&w:L[k])for(int s=0;s<n;s++){V u=w;u.insert(u.begin()+s,n);if(!has(u,P[k]))M.push_back(u);}
   sz[k]=M.size();for(auto&u:M){string t(n,'?');int mx=0,D=0;for(int i=n-1;i>=0;i--){int x=u[i];if(x>mx){t[x-1]='M';mx=x;}else t[x-1]=u[i+1]>x?'U':'D';if(i+1<n&&x>u[i+1])D|=1<<x;}
    T[k][t]++;S[k][D]++;}
   L[k]=M;}
  printf("n=%d sizes %zu %zu %zu %zu | words2314=3124:%d DestopA:%d DestopB:%d\n",n,sz[0],sz[1],sz[2],sz[3],T[0]==T[1],S[0]==S[1],S[2]==S[3]);fflush(stdout);
  if(n<=9){ofstream f(string(v[2])+"/w"+to_string(n));for(auto&x:T[0])f<<x.first<<" "<<x.second<<"\n";}}}
