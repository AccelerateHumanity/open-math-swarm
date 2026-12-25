// Rigorous lower bounds for the contents of W_m^{+-} = C[S_N](e_p x e_q +- e_q x e_p), p=p_m, q=q_m (m=3,4).
// For z a 3-way array and a word t:[N]->rows of lambda, x |-> (sum of coefficients * prod_x z[r1(x)][r2(x)][t(x)])_t is an
// S_N-map V x V -> M^lambda. Antisymmetrising along the columns of a tableau T of shape lambda kills everything in M^lambda
// except S^lambda. So a non-zero value (mod a prime) for u proves that S^lambda occurs in C[S_N]u.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef vector<int> P; const u64 M=2147483647ULL;
int m,N; vector<array<int,2>> cellp,cellq; // (row,col)
u64 z[6][6][20]; mt19937_64 rng(7);
u64 det(vector<vector<u64>> a){int n=a.size();u64 d=1;for(int c=0;c<n;c++){int p=-1;for(int i=c;i<n;i++)if(a[i][c]){p=i;break;}if(p<0)return 0;if(p!=c){swap(a[p],a[c]);d=(M-d)%M;}d=d*a[c][c]%M;u64 e=M-2,b=a[c][c],iv=1;while(e){if(e&1)iv=iv*b%M;b=b*b%M;e>>=1;}for(int i=c+1;i<n;i++)if(a[i][c]){u64 f=a[i][c]*iv%M;for(int j=c;j<n;j++)a[i][j]=(a[i][j]+(M-f)*a[c][j])%M;}}return d;}
int psgn(const P&p){int s=1;for(size_t i=0;i<p.size();i++)for(size_t j=i+1;j<p.size();j++)if(p[i]>p[j])s=-s;return s;}
vector<pair<P,int>> hs; vector<P> qcol;
void initm(){N=m*(m+1)/2;cellp.assign(N,{0,0});cellq=cellp;int x=0;for(int i=m;i>=1;i--){int l=m+1-i;for(int j=0;j<l;j++){cellp[x+j]={i-1,j};cellq[x+j]={i-1,l-1-j};}x+=l;}
 hs.clear();hs.push_back({P(N,0),1});for(int c=0;c<m;c++){P e;for(int x=0;x<N;x++)if(cellp[x][1]==c)e.push_back(x);sort(e.begin(),e.end(),[&](int a,int b){return cellp[a][0]<cellp[b][0];});P p(e.size());iota(p.begin(),p.end(),0);vector<pair<P,int>>n;do{for(auto&h:hs){auto g=h;for(size_t i=0;i<e.size();i++)g.first[e[i]]=p[i];g.second*=psgn(p);n.push_back(g);}}while(next_permutation(p.begin(),p.end()));hs=n;}
 qcol.clear();for(int c=0;c<m;c++){P e;for(int x=0;x<N;x++)if(cellq[x][1]==c)e.push_back(x);sort(e.begin(),e.end(),[&](int a,int b){return cellq[a][0]<cellq[b][0];});qcol.push_back(e);}}
// value of e_p x e_q (tr=0) or e_q x e_p (tr=1) at word t
u64 ev(const P&t,bool tr){u64 s=0;for(auto&h:hs){u64 v=1;for(auto&e:qcol){int k=e.size();vector<vector<u64>>a(k,vector<u64>(k));for(int i=0;i<k;i++)for(int j=0;j<k;j++)a[i][j]=tr?z[j][h.first[e[i]]][t[e[i]]]:z[h.first[e[i]]][j][t[e[i]]];v=v*det(a)%M;if(!v)break;}s=(s+(h.second>0?v:M-v))%M;}return s;}
void gen(int n,int mx,P&c,vector<P>&o){if(!n){o.push_back(c);return;}for(int i=min(n,mx);i>=1;i--){c.push_back(i);gen(n-i,i,c,o);c.pop_back();}}
int main(int c,char**v){m=atoi(v[1]);int tries=atoi(v[2]);initm();vector<P>L;P cc;gen(N,N,cc,L);
 for(auto&l:L){P skip;if(c>3){string s;for(int x:l)s+=to_string(x)+",";if(s!=v[3])continue;}
  P con(l[0],0);for(int x:l)for(int j=0;j<x;j++)con[j]++;bool S=false,A=false;
  for(int tt=0;tt<tries&&!(S&&A);tt++){for(auto&a:z)for(auto&b:a)for(auto&d:b)d=rng()%M;P g(N);iota(g.begin(),g.end(),0);shuffle(g.begin(),g.end(),rng);
   vector<P>cols;int x=0;for(int h:con){cols.push_back(P(g.begin()+x,g.begin()+x+h));x+=h;}u64 F0=0,F1=0;P t(N);
   function<void(size_t,int)>go=[&](size_t i,int s){if(i==cols.size()){u64 a=ev(t,false),b=ev(t,true);F0=(F0+(s>0?a:M-a))%M;F1=(F1+(s>0?b:M-b))%M;return;}P p(cols[i].size());iota(p.begin(),p.end(),0);do{for(size_t j=0;j<p.size();j++)t[cols[i][j]]=p[j];go(i+1,s*psgn(p));}while(next_permutation(p.begin(),p.end()));};
   go(0,1);if((F0+F1)%M)S=true;if((F0+M-F1)%M)A=true;}
  printf("%d %d %d",m,S,A);for(int x:l)printf(" %d",x);puts("");fflush(stdout);}}
