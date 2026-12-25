// Exhaustive check: simplicial complexes on n<=6 points up to isomorphism.
// For each shellable H tests whether H^up is shellable. A complex is a 64-bit mask over the 2^n subsets.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; int n; vector<vector<int>> P;
#define PC __builtin_popcount
bool in(u H,int s){return H>>s&1;}
u canon(u H){u b=~0ULL;for(auto&p:P){u r=0;for(u h=H;h;h&=h-1)r|=1ULL<<p[__builtin_ctzll(h)];b=min(b,r);}return b;}
vector<int> facets(u H){vector<int>f;for(int s=0;s<1<<n;s++)if(in(H,s)){bool m=true;for(int p=0;p<n;p++)if(!(s>>p&1)&&in(H,s|1<<p))m=false;if(m)f.push_back(s);}
 sort(f.begin(),f.end(),[](int a,int b){return PC(a)!=PC(b)?PC(a)>PC(b):a<b;});return f;}
bool can(const vector<int>&f,unsigned done,int i){if(!done||PC(f[i])<2)return true;int F=f[i];vector<int>r;
 for(int j=0;j<(int)f.size();j++)if(done>>j&1&&PC(F&f[j])==PC(F)-1)r.push_back(F&f[j]);
 for(int j=0;j<(int)f.size();j++)if(done>>j&1){bool ok=false;for(int x:r)if((F&f[j]&~x)==0)ok=true;if(!ok)return false;}return true;}
bool dfs(const vector<int>&f,unsigned d,vector<bool>&seen,bool any,vector<int>*o){int m=f.size();if(d==(1u<<m)-1)return true;if(seen[d])return false;seen[d]=true;
 int top=0;for(int i=0;i<m;i++)if(!(d>>i&1)){top=PC(f[i]);break;}
 for(int i=0;i<m;i++)if(!(d>>i&1)&&(any||PC(f[i])==top)&&can(f,d,i)){if(o)o->push_back(f[i]);if(dfs(f,d|1u<<i,seen,any,o))return true;if(o)o->pop_back();}return false;}
bool shell(u H,bool any,vector<int>*o=0){auto f=facets(H);vector<bool>s(1u<<f.size());return dfs(f,0,s,any,o);}
u up(u H){u r=H;for(int s=0;s<1<<n;s++)if(in(H,s))for(int p=0;p<n;p++)r|=1ULL<<(s|1<<p);return r;}
bool flat(u H,int F){for(int I=0;I<1<<n;I++)if((I&~F)==0&&in(H,I))for(int p=0;p<n;p++)if(!(F>>p&1)&&!in(H,I|1<<p))return false;return true;}
bool brsc(u H){int N=1<<n;vector<int>cl(N,N-1);for(int F=0;F<N;F++)if(flat(H,F))for(int s=0;s<N;s++)if((s&~F)==0)cl[s]&=F;
 vector<char>t(N);t[0]=1;for(int s=1;s<N;s++)for(int x=0;x<n;x++)if(s>>x&1&&t[s^1<<x]&&!(cl[s^1<<x]>>x&1))t[s]=1;
 for(int s=0;s<N;s++)if(in(H,s)&&!t[s])return false;return true;}
string str(const vector<int>&f){string r;for(int s:f){for(int x=0;x<n;x++)if(s>>x&1)r+=char('0'+x);r+=' ';}return r;}
int main(int c,char**v){n=atoi(v[1]);bool any=c>2;vector<int>q(n);iota(q.begin(),q.end(),0);
 do{vector<int>p(1<<n);for(int s=0;s<1<<n;s++)for(int x=0;x<n;x++)if(s>>x&1)p[s]|=1<<q[x];P.push_back(p);}while(next_permutation(q.begin(),q.end()));
 u H0=1;for(int x=0;x<n;x++)H0|=1ULL<<(1<<x);set<u>S{canon(H0)};vector<u>L(S.begin(),S.end());
 for(size_t i=0;i<L.size();i++){u H=L[i];for(int s=0;s<1<<n;s++)if(!in(H,s)){bool ok=true;for(int x=0;x<n;x++)if(s>>x&1&&!in(H,s^1<<x))ok=false;if(ok){u K=canon(H|1ULL<<s);if(S.insert(K).second)L.push_back(K);}}}
 map<u,bool>M;long sh=0,bad=0,shb=0,badb=0,badp=0;size_t mf=99;u best=0;
 for(u H:L){if(!shell(H,any))continue;sh++;bool b=brsc(H);shb+=b;u U=canon(up(H));auto it=M.find(U);if(it==M.end())it=M.emplace(U,shell(U,any)).first;
  if(!it->second){bad++;auto f=facets(H);bool pure=PC(f[0])==PC(f.back());badp+=pure;if(f.size()<mf){mf=f.size();best=H;}
   if(b){badb++;}if(b||pure&&f.size()<=5){vector<int>o;shell(H,any,&o);printf("CE brsc=%d pure=%d H: %s| up: %s\n",b,pure,str(o).c_str(),str(facets(up(H))).c_str());}}}
 printf("n=%d complexes=%zu shellable=%ld counterexamples=%ld (pure %ld) | shellable BRSC=%ld, counterexamples=%ld\n",n,L.size(),sh,bad,badp,shb,badb);
 if(best){vector<int>o;shell(best,any,&o);printf("fewest facets: %s\n",str(o).c_str());}}
