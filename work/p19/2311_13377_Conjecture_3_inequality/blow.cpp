// For every T (Ham. cycle fixed), D=max(diam,3), every vertex set B: g = #{strong S>=B} / 2^{n-|B|-(D-1)}.
// g<1 would give (blow up B by large transitive tournaments) violations of the inequality at h ~ n/2. Reports minimum g.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;typedef unsigned U;int n;U o[16];
int bfs(U R,int s){U S=1u<<s,f=S;int k=0;while(S!=R){U g=0;while(f){int u=__builtin_ctz(f);f&=f-1;g|=o[u];}f=g&~S&R;if(!f)return 99;k++;S|=f;}return k;}
int main(int c,char**v){n=atoi(v[1]);ll N=c>2?atoll(v[2]):0;mt19937_64 g(c>3?atoi(v[3]):5);U F=(1u<<n)-1;vector<pair<int,int>>P;
 for(int i=0;i<n;i++)for(int j=i+2;j<n;j++)if(!(i==0&&j==n-1))P.push_back({i,j});int M=P.size();
 vector<U>sets;for(int k=3;k<=n;k++)for(U S=0;S<=F;S++)if(__builtin_popcount(S)==k)sets.push_back(S);
 vector<char>st(F+1);vector<int>f(F+1);map<int,double>best;ll viol=0;
 for(ll x=0;x<(N?N:1LL<<M);x++){memset(o,0,sizeof o);for(int i=0;i<n;i++)o[i]|=1u<<((i+1)%n);double bb=(g()%50+5)/100.;
  for(int b=0;b<M;b++){auto[i,j]=P[b];bool h=N?(g()%100000<bb*100000):(x>>b&1);if(h)o[i]|=1u<<j;else o[j]|=1u<<i;}
  int d=0;for(int i=0;i<n;i++)d=max(d,bfs(F,i));int D=max(d,3);
  fill(f.begin(),f.end(),0);
  for(U S:sets){int k=__builtin_popcount(S);char r=0;
   if(k==3){r=1;for(U a=S;a;a&=a-1)if(__builtin_popcount(o[__builtin_ctz(a)]&S)!=1)r=0;}
   else for(U a=S;a;a&=a-1){int w=__builtin_ctz(a);U T=S&~(1u<<w);if(st[T]&&(o[w]&T)&&(T&~o[w])){r=1;break;}}
   st[S]=r;f[S]=r;}
  for(int i=0;i<n;i++)for(U S=0;S<=F;S++)if(!(S>>i&1))f[S]+=f[S|1u<<i];
  for(U B=0;B<F;B++){double r=f[B]/pow(2.0,n-__builtin_popcount(B)-(D-1));auto it=best.find(d);if(it==best.end()||r<it->second-1e-9){best[d]=r;if(r<1){printf("d=%d g=%.5f B=%x T:",d,r,B);for(int i=0;i<n;i++)printf(" %x",o[i]);puts("");}}if(r<1-1e-9)viol++;}
 }
 printf("n=%d viol=%lld",n,viol);for(auto&q:best)printf(" d%d:min g=%.4f",q.first,q.second);puts("");
}
