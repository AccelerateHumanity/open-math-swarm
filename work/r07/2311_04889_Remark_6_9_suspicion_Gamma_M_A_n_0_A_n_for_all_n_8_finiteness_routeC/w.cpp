// w M L cap "12 23 12" "13": bidirectional search for a derivation in the group
// <s_ij | s^2, disjoint commute, s_ij s_kl s_ik s_jl s_il s_jk>, words of length<=L
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef vector<int> V;
int I[8][8]; string nm[16];
int L;
struct Tab{ vector<u> k; vector<u> p; size_t n=0,m; Tab(size_t c){m=1;while(m<c*3/2)m*=2;k.assign(m,~0ull);p.assign(m,0);}
 size_t f(u x){size_t h=(x*0x9E3779B97F4A7C15ull)>>20&(m-1);while(k[h]!=~0ull&&k[h]!=x)h=(h+1)&(m-1);return h;}
 bool has(u x){return k[f(x)]==x;} bool ins(u x,u q){size_t h=f(x);if(k[h]==x)return false;k[h]=x;p[h]=q;n++;return true;} u par(u x){return p[f(x)];}};
u enc(const V&w){u r=0;for(int x:w)r=r<<4|x;return r;}
V dec(u r){V w;while(r){w.push_back(r&15);r>>=4;}reverse(w.begin(),w.end());return w;}
int main(int c,char**v){int M=atoi(v[1]);L=atoi(v[2]);size_t cap=atoll(v[3]);int q=0;
 for(int i=1;i<=M;i++)for(int j=i+1;j<=M;j++){I[i][j]=I[j][i]=++q;nm[q]=to_string(i)+to_string(j);}
 map<V,set<V>> R; 
 for(int i=1;i<=M;i++)for(int j=1;j<=M;j++)for(int k=1;k<=M;k++)for(int l=1;l<=M;l++){if(i==j||i==k||i==l||j==k||j==l||k==l)continue;
  R[{I[i][j],I[k][l]}].insert({I[k][l],I[i][j]});
  V w={I[i][j],I[k][l],I[i][k],I[j][l],I[i][l],I[j][k]};
  for(int r=0;r<6;r++){rotate(w.begin(),w.begin()+1,w.end());for(int s=0;s<2;s++){for(int t=1;t<6;t++){V a(w.begin(),w.begin()+t),b(w.begin()+t,w.end());reverse(b.begin(),b.end());R[a].insert(b);}reverse(w.begin(),w.end());}}}
 unordered_map<u,vector<V>> Q; for(auto&x:R){auto&y=Q[enc(x.first)];for(auto&z:x.second)y.push_back(z);}
 auto parse=[&](string s){stringstream ss(s);string t;V w;while(ss>>t)w.push_back(I[t[0]-'0'][t[1]-'0']);return w;};
 u a=enc(parse(v[4])),b=enc(parse(v[5]));Tab A(cap),B(cap);A.ins(a,a);B.ins(b,b);vector<u>fa{a},fb{b};
 auto pr=[&](u x){for(int y:dec(x))printf(" %s",nm[y].c_str());puts("");};
 while(fa.size()&&fb.size()){bool f=fa.size()<=fb.size();auto&F=f?fa:fb;Tab&S=f?A:B;Tab&O=f?B:A;vector<u>nx;
  for(u ww:F){V w=dec(ww);int l=w.size();for(int i=0;i<l;i++)for(int k=1;k<=5&&i+k<=l;k++){V sub(w.begin()+i,w.begin()+i+k);auto it=Q.find(enc(sub));if(it==Q.end())continue;
    for(auto&r:it->second){V z(w.begin(),w.begin()+i);auto put=[&](int x){if(z.size()&&z.back()==x)z.pop_back();else z.push_back(x);};for(int x:r)put(x);for(int j=i+k;j<l;j++)put(w[j]);
     if((int)z.size()>L)continue;u e=enc(z);if(S.ins(e,ww)){nx.push_back(e);if(O.has(e)){vector<u>p{e};while(A.par(p.back())!=p.back())p.push_back(A.par(p.back()));reverse(p.begin(),p.end());u y=e;while(B.par(y)!=y){y=B.par(y);p.push_back(y);}printf("FOUND L=%d steps=%zu\n",L,p.size()-1);for(u x:p)pr(x);return 0;}}
     if(S.n>=cap){printf("cap L=%d %zu %zu\n",L,A.n,B.n);return 1;}}}}
  F=nx;}
 printf("exhausted L=%d %zu %zu\n",L,A.n,B.n);return 1;}
