// adversarial beam search: from the pi in S_m with fewest admissible rho, take all one-point extensions, keep the lowest counts.
// usage: beam start_m end_m width seconds_per_level
#include <bits/stdc++.h>
using namespace std;typedef vector<int> V;int m,s[64];bool u[64];long cnt,cap;
static inline bool bad(int k){int c=s[k],H=1e9,Hp=-1,L=-1,Lp=-1;for(int i=k-1;i>=0;i--){int x=s[i];if(x<c){if(L<x){if(L>=0&&Hp>=0&&Lp<Hp)return true;L=x;Lp=i;}}else if(x<H){H=x;Hp=i;}}return false;}
void rec(int g){if(cnt>=cap)return;if(g==m-1){cnt++;return;}for(int v=1;v<m;v++)if(!u[v]){s[2*g+1]=2*v;if(bad(2*g+1)||bad(2*g+2))continue;u[v]=1;rec(g+1);u[v]=0;}}
long count(const V&p,long c){m=p.size();for(int i=0;i<m;i++)s[2*i]=2*p[i]-1;memset(u,0,sizeof u);cnt=0;cap=c;rec(0);return cnt;}
V inv(const V&p){V q(p.size());for(size_t i=0;i<p.size();i++)q[p[i]-1]=i+1;return q;}
V rc(const V&p){int n=p.size();V q(n);for(int i=0;i<n;i++)q[n-1-i]=n+1-p[i];return q;}
V canon(const V&p){V a=inv(p),b=rc(p),c=rc(a);return min(min(p,a),min(b,c));}
int main(int a,char**v){int m0=atoi(v[1]),m1=atoi(v[2]);size_t W=atoi(v[3]);double tl=atof(v[4]);multimap<long,V>B;
 {V p(m0);iota(p.begin(),p.end(),1);do if(canon(p)==p){long c=count(p,B.size()>=W?prev(B.end())->first:1000000000);if(B.size()<W||c<prev(B.end())->first){B.insert({c,p});if(B.size()>W)B.erase(prev(B.end()));}}while(next_permutation(p.begin(),p.end()));}
 for(int q=m0;;q++){printf("m=%d kept %zu counts %ld..%ld ; lowest:",q,B.size(),B.begin()->first,prev(B.end())->first);int z=0;for(auto&e:B){if(z++>=3)break;printf(" [");for(int x:e.second)printf("%d ",x);printf("]=%ld",e.first);}puts("");fflush(stdout);if(q==m1||B.begin()->first==0)break;
  multimap<long,V>N;set<V>seen;auto t0=chrono::steady_clock::now();long tried=0;bool cut=false;for(auto&e:B){if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>tl){cut=true;break;}for(int i=0;i<=q;i++)for(int x=1;x<=q+1;x++){V p;for(int j=0;j<=q;j++){if(j==i)p.push_back(x);if(j<q)p.push_back(e.second[j]>=x?e.second[j]+1:e.second[j]);}
    p=canon(p);if(!seen.insert(p).second)continue;tried++;long c=count(p,N.size()>=W?prev(N.end())->first:1000000000);if(N.size()<W||c<prev(N.end())->first){N.insert({c,p});if(N.size()>W)N.erase(prev(N.end()));}}}
  printf("  extensions tried %ld%s\n",tried,cut?" (time limit)":"");B.swap(N);}}
