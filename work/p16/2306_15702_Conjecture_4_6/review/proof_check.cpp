// Independent check (reviewer, PROOF part) of each inequality of the Lean proof, connected or not.
// All bipartite graphs with colour classes a+b<=7, then random ones (many of large diameter).
#include <bits/stdc++.h>
using namespace std; typedef long long ll; const int INF=1000;
ll cnt=0; int bad=0; void need(bool c,const char*s){if(!c){printf("FAIL %s\n",s);if(++bad>10)exit(1);}}
ll run(int a,int b,const vector<vector<char>>&A,bool&conn,ll&E){ // vertices 0..a-1 | a..n-1
  int n=a+b; cnt++; vector<vector<int>>D(n,vector<int>(n,INF)),N(n);
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(A[i][j])N[i].push_back(j);
  for(int s=0;s<n;s++){D[s][s]=0;vector<int>q{s};for(size_t h=0;h<q.size();h++)for(int w:N[q[h]])if(D[s][w]==INF){D[s][w]=D[s][q[h]]+1;q.push_back(w);}}
  conn=true;for(int i=0;i<n;i++)conn&=D[0][i]<INF;
  auto nn=[&](int u,int v){int r=0;for(int z=0;z<n;z++)r+=D[z][u]<D[z][v];return r;};
  vector<vector<int>>M(n,vector<int>(n));for(int i=0;i<n;i++)for(int j=0;j<n;j++)M[i][j]=nn(i,j);
  ll es=0;E=0;for(int u=0;u<a;u++)for(int v:N[u]){E++;for(int x=0;x<n;x++)if(x!=u&&x!=v)es+=M[x][u]+M[x][v];}
  auto side=[&](int x){return x<a;}; ll tot=0,DS[2]={0,0};for(int i=0;i<n;i++)DS[side(i)]+=(ll)N[i].size()*N[i].size();
  double bound=2.0*E*E-2.0*E+(double)n*n*E-(double)n*(DS[0]+DS[1]);
  for(int s=0;s<2;s++){ ll aa=s?a:b,bb=s?b:a; ll K=0,C2=0,mainS=0;
   for(int y=0;y<n;y++)if(side(y)==s){ auto&d=D[y]; ll dy=N[y].size(),c=bb-dy; C2+=c*c;
    vector<int>S,W,F;for(int x=0;x<n;x++){if(side(x)==s){if(x!=y)S.push_back(x);}else if(!A[y][x])W.push_back(x);}
    vector<char>far(n,0);for(int u:S){bool cn=false;for(int w:N[u])cn|=A[y][w];if(!cn){far[u]=1;F.push_back(u);}}
    vector<ll>k(n,0);ll Ky=0,anti=0,h=0,hs=0;
    for(int u:S)for(int x:S)k[u]+=(d[x]<d[u])-(d[x]>d[u]);
    for(int u:F){Ky+=(ll)N[u].size()*k[u];ll cu=bb-N[u].size();anti+=cu*cu-c*c;need((ll)N[u].size()<=c,"deg<=c");if(k[u]>0){h++;hs+=k[u];}}
    need(hs<=h*((ll)S.size()-h),"kap_sum"); need(16*bb*Ky<=9*aa*aa*c*c+4*aa*anti,"kap_bound"); K+=Ky;
    for(int u=0;u<n;u++)if(side(u)==s){ll ps=0;for(int v:N[u]){
      ll R=0;for(int x=0;x<n;x++)R+=(d[x]<d[u])+(d[x]<d[v]); R-=d[u]!=d[v]; tot+=R;
      ll rhs=(u!=y?1+dy:0)+(A[y][v]?1:n)-1;
      if(far[u]){ll p=0;for(int x:W)p+=(d[x]<d[u])-(d[x]>=d[v]);ps+=p;rhs+=k[u]+p;}
      need(R<=rhs,"R_bound");} need(4*ps<=c*c,"ppi_sum");}
   }
   need(C2==aa*bb*bb-2*bb*E+DS[s],"C2 identity"); need(16*bb*K<=9*aa*aa*C2,"side K"); bound+=K+aa*C2/4.0;}
  need(tot==es,"exchange"); need(es<=bound+1e-6,"assembled"); need(8*(es+2*E)<=(ll)n*n*n*n,"final"); return es;}
int main(){
 for(int n=1;n<=8;n++){ll best=-1,bc=-1;for(int a=0;a<=n/2;a++){int b=n-a; for(ll m=0;m<(1LL<<(a*b));m++){
   vector<vector<char>>A(n,vector<char>(n,0));for(int i=0;i<a;i++)for(int j=0;j<b;j++)if(m>>(i*b+j)&1)A[i][a+j]=A[a+j][i]=1;
   bool c;ll E;ll e=run(a,b,A,c,E);best=max(best,e);if(c)bc=max(bc,e);}}
  ll q=n*n/4;printf("n=%d max all %lld, connected %lld, 2q(q-1)=%lld\n",n,best,bc,2*q*(q-1));fflush(stdout);}
 mt19937 r(7);double mx=0;for(int t=0;t<60000;t++){int n=9+r()%22,a=1+r()%(n-1),b=n-a,L=1+r()%8;double p=(r()%3)*.03,k=r()%2?1:.6;
  vector<int>x(n);for(auto&z:x)z=min(r()%(L+1),r()%2?(unsigned)L:r()%(L+1));vector<vector<char>>A(n,vector<char>(n,0));auto U=[&]{return r()/4294967296.0;};
  for(int i=0;i<a;i++)for(int j=a;j<n;j++)if((abs(x[i]-x[j])<=1&&U()<k)||U()<p)A[i][j]=A[j][i]=1;
  bool c;ll E;ll e=run(a,b,A,c,E);mx=max(mx,8.0*(e+2*E)/((double)n*n*n*n));}
 printf("graphs checked %lld, failures %d, random max 8(espr+2E)/n^4 %.4f\n",cnt,bad,mx);
 for(int n=2;n<=40;n++){int a=n/2,b=n-a;vector<vector<char>>A(n,vector<char>(n,0));for(int i=0;i<a;i++)for(int j=a;j<n;j++)A[i][j]=A[j][i]=1;bool c;ll E;ll e=run(a,b,A,c,E),q=n*n/4;need(e==2*q*(q-1),"K formula");need(8*e>=(ll)n*n*n*n-8LL*n*n,"lower");}
 printf("complete bipartite n=2..40 done, failures %d\n",bad);}
