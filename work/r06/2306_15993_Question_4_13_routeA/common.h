#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; typedef vector<V> Dom; typedef unsigned U;
// law for sorted triple a<b<c (labels): code 0..5 = (which of a,b,c)*2 + (0: never top, 1: never bottom)
struct Laws{ int n; vector<U> t[20],b[20]; Laws(int n):n(n){} void add(int a,int b_,int c,int code){int e[3]={a,b_,c};int x=e[code/2];U m=(1u<<a|1u<<b_|1u<<c)&~(1u<<x);(code&1?b:t)[x].push_back(m);} };
struct Enum{ const Laws&L; int cap; long nodes=0,maxnodes; Dom D; V s; bool over=false; Enum(const Laws&L,int cap,long mn):L(L),cap(cap),maxnodes(mn){rec(0);}
 void rec(U used){ if(over)return; if(++nodes>maxnodes){over=true;return;} if((int)s.size()==L.n){D.push_back(s);if((int)D.size()>cap)over=true;return;}
  for(int v=0;v<L.n;v++)if(!(used>>v&1)){bool ok=true;for(U m:L.t[v])if(!(used&m)){ok=false;break;} if(ok)for(U m:L.b[v])if((used&m)==m){ok=false;break;} if(!ok)continue; s.push_back(v);rec(used|1u<<v);s.pop_back();}}};
// maximality: is there an order whose addition keeps every triple satisfying SOME never condition (also never-middle), and is not in D?
struct Maxl{ int n; vector<array<unsigned char,3>> st; set<V> S; V s; bool found=false; long nodes=0; 
 int id(int a,int b,int c){if(a>b)swap(a,b);if(b>c)swap(b,c);if(a>b)swap(a,b);return (a*n+b)*n+c;}
 Maxl(const Dom&D):n(D[0].size()),st(n*n*n,{0,0,0}),S(D.begin(),D.end()){for(auto&p:D)for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){auto&x=st[id(p[i],p[j],p[k])];int r=0;(void)r;x[0]|=bit(p[i],p[j],p[k],p[i]);x[1]|=bit(p[i],p[j],p[k],p[j]);x[2]|=bit(p[i],p[j],p[k],p[k]);}}
 static int bit(int a,int b,int c,int x){return 1<<((a<x)+(b<x)+(c<x));}
 bool condorcet(){for(auto&x:st)if(x[0]==7&&x[1]==7&&x[2]==7)return false;return true;}
 void rec(U used){ if(found)return; nodes++; int m=s.size(); if(m==n){if(!S.count(s))found=true;return;}
  for(int v=0;v<n&&!found;v++)if(!(used>>v&1)){bool ok=true;for(int i=0;i<m&&ok;i++)for(int w=0;w<n;w++)if(w!=v&&!(used>>w&1)){int a=s[i];auto&x=st[id(a,v,w)];if((x[0]|bit(a,v,w,a))==7&&(x[1]|bit(a,v,w,v))==7&&(x[2]|bit(a,v,w,w))==7){ok=false;break;}} if(!ok)continue; s.push_back(v);rec(used|1u<<v);s.pop_back();}}
 bool maximal(){rec(0);return !found;}};
int fixedp(const Dom&D){int n=D[0].size();vector<char>v(n*n,0);for(auto&p:D)for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)v[p[i]*n+p[j]]=1;int c=0;for(char x:v)c+=x;return n*(n-1)-c;}
Dom canon(const Dom&D){int n=D[0].size();Dom best;for(auto&r:D)for(int rv=0;rv<2;rv++){V l(n);for(int i=0;i<n;i++)l[r[i]]=rv?n-1-i:i;Dom E;for(auto&o:D){V q(n);for(int i=0;i<n;i++)q[rv?n-1-i:i]=l[o[i]];E.push_back(q);}sort(E.begin(),E.end());if(best.empty()||E<best)best=E;}return best;}
// one valid peak-pit law per triple, or -1
int lawOf(const Dom&D,int a,int b,int c){int tp=0,bt=0;int e[3]={a,b,c};for(auto&p:D){int f=-1,l=-1;for(int x:p)for(int k=0;k<3;k++)if(e[k]==x){if(f<0)f=k;l=k;}tp|=1<<f;bt|=1<<l;}for(int k=0;k<3;k++){if(!(tp>>k&1))return 2*k;if(!(bt>>k&1))return 2*k+1;}return -1;}
void pr(const Dom&D){for(auto&p:D){for(int x:p)putchar("0123456789abcdefghij"[x]);putchar(' ');}puts("");}
Dom rd(const string&l){stringstream s(l);string x;Dom D;while(s>>x){V o;for(char h:x)o.push_back(h>='a'?h-'a'+10:h-'0');D.push_back(o);}int m=99;for(auto&p:D)for(int x:p)m=min(m,x);for(auto&p:D)for(int&x:p)x-=m;return D;}
