// Symmetric / alternating Kronecker squares modulo a prime, via power sums and Murnaghan-Nakayama.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64; typedef __int128 LL; typedef vector<int> P;
const u64 M=2305843009213693951ULL; // 2^61-1
u64 mul(u64 a,u64 b){return (u64)((unsigned __int128)a*b%M);} u64 add(u64 a,u64 b){a+=b;return a>=M?a-M:a;}
u64 pw(u64 a,u64 e){u64 r=1;while(e){if(e&1)r=mul(r,a);a=mul(a,a);e>>=1;}return r;} u64 inv(u64 a){return pw(a,M-2);}
struct H{size_t operator()(const P&p)const{size_t h=1469598103934665603ULL;for(int x:p){h^=x+1;h*=1099511628211ULL;}return h;}};
vector<vector<P>> parts; vector<unordered_map<P,int,H>> idx;
void gen(int n,int mx,P&c,vector<P>&o){if(!n){o.push_back(c);return;}for(int i=min(n,mx);i>=1;i--){c.push_back(i);gen(n-i,i,c,o);c.pop_back();}}
void init(int n){parts.resize(n+1);idx.resize(n+1);for(int j=0;j<=n;j++){P c;parts[j].clear();idx[j].clear();gen(j,j,c,parts[j]);for(int i=0;i<(int)parts[j].size();i++)idx[j][parts[j][i]]=i;}}
// all shapes got by adding (dir=1) or removing (dir=-1) a rim hook of size k, with sign
void hooks(const P&p,int k,int dir,vector<pair<P,int>>&o){o.clear();int L=p.size()+(dir>0?k:0);vector<int>b(L);for(int i=0;i<L;i++)b[i]=(i<(int)p.size()?p[i]:0)+L-1-i;
 for(int i=0;i<L;i++){int t=b[i]+dir*k;if(t<0)continue;bool ok=true;int c=0;for(int j=0;j<L;j++)if(j!=i){if(b[j]==t){ok=false;break;}if((b[j]>b[i]&&b[j]<t)||(b[j]<b[i]&&b[j]>t))c++;}if(!ok)continue;vector<int>d=b;d[i]=t;sort(d.rbegin(),d.rend());P q;for(int j=0;j<L;j++){int v=d[j]-(L-1-j);if(v>0)q.push_back(v);}o.push_back({q,c&1?-1:1});}}
typedef map<P,u64> F; // power sum polynomial, parts weakly decreasing
u64 zinv(const P&m){u64 z=1;for(size_t i=0;i<m.size();){size_t j=i;while(j<m.size()&&m[j]==m[i])j++;for(size_t t=1;t<=j-i;t++)z=mul(z,mul(m[i],t));i=j;}return inv(z);}
// character values chi^rho on all classes with parts allowed by f
void chars(const unordered_map<P,u64,H>&v,int rem,int mx,P&c,function<bool(int)>f,F&o){if(!rem){o[c]=v.count(P())?v.at(P()):0;return;}if(v.empty())return;
 vector<pair<P,int>>h;for(int k=min(rem,mx);k>=1;k--)if(f(k)){unordered_map<P,u64,H>w;for(auto&x:v){hooks(x.first,k,-1,h);for(auto&y:h){u64&z=w[y.first];z=add(z,y.second>0?x.second:(x.second?M-x.second:0));}}c.push_back(k);chars(w,rem-k,k,c,f,o);c.pop_back();}}
void allc(int rem,int mx,P&c,function<void(const P&)>g){if(!rem){g(c);return;}for(int k=min(rem,mx);k>=1;k--){c.push_back(k);allc(rem-k,k,c,g);c.pop_back();}}
// T = ch(V tensor V), Df = ch(S^2 V - A^2 V); core=true if V is a 2-core (chi vanishes unless all parts odd)
void squares(const P&rho,bool core,F&T,F&Df){int n=0;for(int x:rho)n+=x;F ch;P c;unordered_map<P,u64,H>v;v[rho]=1;chars(v,n,n,c,[&](int k){return !core||k%2;},ch);
 T.clear();Df.clear();for(auto&x:ch)if(x.second)T[x.first]=mul(mul(x.second,x.second),zinv(x.first));
 c.clear();allc(n,n,c,[&](const P&m){P s;for(int x:m)if(x%2)s.push_back(x);else{s.push_back(x/2);s.push_back(x/2);}sort(s.rbegin(),s.rend());auto it=ch.find(s);if(it!=ch.end()&&it->second)Df[m]=mul(it->second,zinv(m));});}
F prod(const F&a,const F&b){F r;for(auto&x:a)for(auto&y:b){P q(x.first.size()+y.first.size());merge(x.first.begin(),x.first.end(),y.first.begin(),y.first.end(),q.begin(),greater<int>());u64&z=r[q];z=add(z,mul(x.second,y.second));}return r;}
map<pair<int,int>,vector<vector<pair<int,int>>>> cache;
vector<u64> toSchur(const F&f,int n){ // trie on parts read from the largest: result(prefix node)=sum over children p_k*result(child)
 vector<pair<P,u64>>a(f.begin(),f.end());
 function<vector<u64>(int,int,int,int)>go=[&](int l,int r,int d,int rem)->vector<u64>{vector<u64>res(parts[rem].size(),0);if(!rem){for(int i=l;i<r;i++)res[0]=add(res[0],a[i].second);return res;}
  for(int i=l;i<r;){int j=i,k=a[i].first[d];while(j<r&&a[j].first[d]==k)j++;vector<u64>s=go(i,j,d+1,rem-k);
   auto key=make_pair(rem-k,k);auto it=cache.find(key);if(it==cache.end()){vector<vector<pair<int,int>>>t(parts[rem-k].size());vector<pair<P,int>>h;for(size_t u=0;u<t.size();u++){hooks(parts[rem-k][u],k,1,h);for(auto&y:h)t[u].push_back({idx[rem][y.first],y.second});}it=cache.emplace(key,t).first;}
   for(size_t u=0;u<s.size();u++)if(s[u])for(auto&y:it->second[u])res[y.first]=add(res[y.first],y.second>0?s[u]:M-s[u]);
   i=j;}return res;};
 return go(0,a.size(),0,n);}
string str(const P&p){string s="(";for(size_t i=0;i<p.size();){size_t j=i;while(j<p.size()&&p[j]==p[i])j++;s+=(i?",":"")+to_string(p[i])+(j-i>1?"^"+to_string(j-i):"");i=j;}return s+")";}
P stair(int m){P r;for(int i=m;i>=1;i--)r.push_back(i);return r;}
