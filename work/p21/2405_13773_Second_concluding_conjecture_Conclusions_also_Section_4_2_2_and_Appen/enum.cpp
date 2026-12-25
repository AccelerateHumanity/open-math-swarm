// enum n t m [filter]: exhaustive list of spanning vertices of P_CM(n,t) with values {0,1/m};
// root 0, terminals 0..t-1. Prints those with a Steiner node of in-degree != 1.
// Flags: C = has a 2-cycle, B = also vertex of the bidirected cut polytope P_BCR.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef vector<vector<ll>> M; const ll P=2147483647;
ll pw(ll a,ll e){ll r=1;for(;e;e>>=1,a=a*a%P)if(e&1)r=r*a%P;return r;}
int rk(M&A,int c){int r=0;for(int j=0;j<c&&r<(int)A.size();j++){int p=r;while(p<(int)A.size()&&!A[p][j])p++;if(p==(int)A.size())continue;swap(A[p],A[r]);ll iv=pw(A[r][j],P-2);
 for(size_t i=r+1;i<A.size();i++)if(A[i][j]){ll f=A[i][j]*iv%P;for(int k=j;k<c;k++)A[i][k]=((A[i][k]-f*A[r][k])%P+P)%P;}r++;}return r;}
int n,t,m; int in_[12]; ll nv=0,bad=0,badnc=0,badB=0,badBnc=0; bool nocyc=false;
void test(){int T=(1<<t)-1;int out[12]={};for(int v=1;v<n;v++)for(int u=0;u<n;u++)if(in_[v]>>u&1)out[u]++;
 for(int v=t;v<n;v++){int d=__builtin_popcount(in_[v]);if(2*d>out[v]||d+out[v]==0)return;}
 bool cyc=false;for(int v=1;v<n;v++)for(int u=1;u<v;u++)if((in_[v]>>u&1)&&(in_[u]>>v&1))cyc=true; if(cyc&&nocyc)return;
 vector<int> tight;for(int W=2;W<(1<<n);W+=2){if(!(W&T))continue;int s=0;for(int v=1;v<n;v++)if(W>>v&1)s+=__builtin_popcount(in_[v]&~W);if(s<m)return;if(s==m)tight.push_back(W);}
 vector<pair<int,int>>S;for(int v=1;v<n;v++)for(int u=0;u<n;u++)if(in_[v]>>u&1)S.push_back({u,v});int c=S.size();
 M A;for(int W:tight){vector<ll>r(c);for(int k=0;k<c;k++)r[k]=(W>>S[k].second&1)&&!(W>>S[k].first&1);A.push_back(r);}
 M B=A;for(int v=1;v<n;v++)if(__builtin_popcount(in_[v])==m){vector<ll>r(c);for(int k=0;k<c;k++)r[k]=S[k].second==v;A.push_back(r);}
 for(int v=t;v<n;v++)if(2*__builtin_popcount(in_[v])==out[v]){vector<ll>r(c);for(int k=0;k<c;k++)r[k]=S[k].second==v?2:S[k].first==v?P-1:0;A.push_back(r);}
 if(rk(A,c)<c)return; nv++; bool b=false;for(int v=t;v<n;v++)if(__builtin_popcount(in_[v])!=1)b=true; if(!b)return;
 if(m==2)for(int k=0;k<c;k++)for(int l=0;l<k;l++)if(S[k].first==S[l].second&&S[k].second==S[l].first){vector<ll>r(c);r[k]=r[l]=1;B.push_back(r);}
 bool isB=rk(B,c)==c; bad++;if(!cyc)badnc++;if(isB)badB++;if(isB&&!cyc)badBnc++;
 if(bad<=2000000){printf("%s%s ",cyc?"C":"-",isB?"B":"-");for(auto&e:S)printf("%d%d ",e.first,e.second);puts("");}}
void rec(int v){if(v==n){test();return;}for(int s=0;s<(1<<n);s++){if(s>>v&1)continue;int d=__builtin_popcount(s);if(v<t?d!=m:d>m)continue;
  if(nocyc){bool ok=true;for(int u=1;u<v;u++)if((s>>u&1)&&(in_[u]>>v&1))ok=false;if(!ok)continue;}
  if(v>1&&v<t&&false)continue; in_[v]=s;rec(v+1);}}
int main(int a,char**g){n=atoi(g[1]);t=atoi(g[2]);m=atoi(g[3]);nocyc=a>4;rec(1);
 fprintf(stderr,"n=%d t=%d m=%d nocyc=%d vertices=%lld bad=%lld bad_no2cycle=%lld bad_BCRvertex=%lld both=%lld (labelled)\n",n,t,m,nocyc,nv,bad,badnc,badB,badBnc);}
