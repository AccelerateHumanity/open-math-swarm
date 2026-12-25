// LT((1)^k+mu) vs LT(mu), k=l(mu), l(mu)+1. args: nmin nmax statecap  (n=|lambda|)
#include <bits/stdc++.h>
using namespace std; typedef vector<int> P; typedef unsigned __int128 U; typedef long double ld;
size_t CAP; P conj(const P&l){P c; if(l.empty())return c; for(int i=1;i<=l[0];i++){int t=0;for(int x:l)t+=x>=i;c.push_back(t);}return c;}
bool dom(const P&a){P b=conj(a);int s=0,t=0;for(size_t i=0;i<max(a.size(),b.size());i++){if(i<a.size())s+=a[i];if(i<b.size())t+=b[i];if(s<t)return false;}return true;}
bool wide(const P&l){int m=l.size();for(int s=1;s<(1<<m);s++){P a;for(int i=0;i<m;i++)if(s>>i&1)a.push_back(l[i]);if(!dom(a))return false;}return true;}
// returns count as long double (exact while <2^64); -1 if cap
ld LT(const P&l){ int m=l.size(),w=l[0]; P c=conj(l); typedef array<unsigned char,12> S; struct H{size_t operator()(const S&s)const{unsigned long long h=1469598103934665603ULL;for(auto x:s)h=(h^x)*1099511628211ULL;return h^(h>>29);}};
 auto canon=[&](S&s){ // sort columns of equal length; sort value classes heuristically (skip values)
  for(int i=0;i<w;){int j=i;while(j<w&&c[j]==c[i])j++;sort(s.begin()+i,s.begin()+j);i=j;}
  // values with equal c: order by signature (multiset of columns idx), relabel once
  array<pair<unsigned,int>,12> k; for(int v=0;v<w;v++){unsigned g=0;for(int i=0;i<w;i++)if(s[i]>>v&1)g|=1u<<i;k[v]={g,v};}
  for(int i=0;i<w;){int j=i;while(j<w&&c[j]==c[i])j++;sort(k.begin()+i,k.begin()+j);i=j;}
  S t{};for(int v=0;v<w;v++)for(int i=0;i<w;i++)if(s[i]>>k[v].second&1)t[i]|=1<<v; s=t;
  for(int i=0;i<w;){int j=i;while(j<w&&c[j]==c[i])j++;sort(s.begin()+i,s.begin()+j);i=j;} };
 unordered_map<S,ld,H> cur,nx; S z{};cur[z]=1;
 for(int r=0;r<m;r++){ nx.clear(); int left=m-r-1;
  for(auto&[s,x]:cur){ int cnt[12]={};for(int i=0;i<w;i++)for(int v=0;v<w;v++)cnt[v]+=s[i]>>v&1; int must=0,can=0;for(int v=0;v<w;v++){int rem=c[v]-cnt[v]; if(rem>left)must|=1<<v; if(rem>0)can|=1<<v;}
   if(__builtin_popcount(must)>l[r]||__builtin_popcount(can)<l[r])continue; S t=s; ld xx=x;
   function<void(int,int)> go=[&](int i,int used){ if(i==l[r]){ if(must&~used)return; 
      // columns done after row r must have right fill automatically; future row check: next rows column feasibility skipped
      S u=t;canon(u);nx[u]+=xx;return;} if(__builtin_popcount(must&~used)>l[r]-i)return; int o=can&~used&~t[i]; while(o){int b=o&-o;o^=b;t[i]|=b;go(i+1,used|b);t[i]^=b;} };
   go(0,0); if(nx.size()>CAP)return -1; }
  swap(cur,nx);} ld s=0;for(auto&[a,x]:cur)s+=x;return s;}
int main(int a,char**v){int n0=atoi(v[1]),n1=atoi(v[2]);CAP=atol(v[3]); int ml=a>4?atoi(v[4]):8;
 printf("chk %.0Lf %.0Lf %.0Lf %.0Lf\n",LT({6,5,4,3,3}),LT({6,5,5,3,2,1}),LT({6,5,5,3,3,1}),LT({6,6,5,3,2,1}));
 map<P,ld> memo; auto L=[&](const P&p){auto it=memo.find(p);if(it!=memo.end())return it->second;return memo[p]=LT(p);};
 for(int n=n0;n<=n1;n++){int ok=0,cap=0,zero=0; ld mr=1e30; P mm; function<void(P&,int,int)> gen=[&](P&p,int rest,int mx){ if(!rest){ int k=p.size(); if(k>ml)return; if(p[0]>7||!wide(p))return; for(int e=0;e<2;e++){ if(k+e+accumulate(p.begin(),p.end(),0)!=n)continue; P q=p;if(e)q.push_back(0);for(int&x:q)x++; ld A=L(p); if(A<0){cap++;continue;} ld B=L(q); if(B<0){cap++;continue;} if(A==0)zero++; if(B<A){printf("FAIL mu=");for(int x:p)printf("%d ",x);printf(" e=%d LT(mu)=%.0Lf LT(lam)=%.0Lf\n",e,A,B);fflush(stdout);} else {ok++;if(A>0&&B/A<mr)mr=B/A,mm=q;} } return;} for(int x=min(mx,rest);x>=1;x--){p.push_back(x);gen(p,rest-x,x);p.pop_back();} };
  for(int s=1;s<n;s++){P p;if(s+1<=n)gen(p,s,s);} printf("n=%d ok=%d cap=%d zero=%d minratio=%.3Lf at",n,ok,cap,zero,mr);for(int x:mm)printf(" %d",x);puts("");fflush(stdout);} }
