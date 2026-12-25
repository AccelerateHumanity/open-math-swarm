// E8 (or any simply-laced finite): stdin lines = 0/1 strings of length N (label set A, roots sorted by (height,lex)).
// decides whether s_beta (beta = last root) is reachable from e by increasing steps with labels in A.
// x is stored as nu = rho - x^{-1}rho in root coordinates. down step: (x^{-1}rho,alpha)<0.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef array<int,8> V;
int n=8,C[8][8]; vector<V> R;
int ip(const V&a,const V&b){int s=0;for(int i=0;i<8;i++)for(int j=0;j<8;j++)s+=a[i]*C[i][j]*b[j];return s;}
int ht(const V&a){int s=0;for(int x:a)s+=x;return s;}
u key(const V&v){u k=0;for(int x:v)k=k<<8|(u)(x&255);return k;}
int main(int c,char**av){ size_t lim=c>1?atoll(av[1]):50000000; for(int i=0;i<8;i++)C[i][i]=2; int E[7][2]={{0,2},{2,3},{3,4},{4,5},{5,6},{6,7},{1,3}}; for(auto&e:E)C[e[0]][e[1]]=C[e[1]][e[0]]=-1;
 set<V> S; vector<V> st; for(int i=0;i<8;i++){V e{};e[i]=1;S.insert(e);st.push_back(e);} while(st.size()){V r=st.back();st.pop_back();for(int i=0;i<8;i++){V e{};e[i]=1;int d=ip(r,e);if(d<0){V q=r;q[i]-=d;if(S.insert(q).second)st.push_back(q);}}}
 R.assign(S.begin(),S.end()); sort(R.begin(),R.end(),[](const V&a,const V&b){return make_pair(ht(a),a)<make_pair(ht(b),b);}); int N=R.size(); vector<V> Rw(N); for(int k=0;k<N;k++)for(int i=0;i<8;i++){Rw[k][i]=0;for(int j=0;j<8;j++)Rw[k][i]+=C[i][j]*R[k][j];}
 string s; while(cin>>s){ vector<int> L; for(int k=0;k<N;k++)if(s[k]=='1')L.push_back(k); V T=R[N-1]; V v; for(int i=0;i<8;i++)v[i]=T[i]*ht(T); // nu
  struct F{V v;int a;}; unordered_map<u,pair<u,int>> par; vector<V> q{v}; par[key(v)]={0,-1}; bool f=false; while(q.size()&&!f&&par.size()<lim){V x=q.back();q.pop_back(); for(int k:L){int d=0;for(int i=0;i<8;i++)d+=Rw[k][i]*x[i]; int g=ht(R[k])-d; if(g<0){V y=x;for(int i=0;i<8;i++)y[i]+=g*R[k][i]; bool ok=true; if(!par.emplace(key(y),make_pair(key(x),k)).second)continue; if(y==V{}){f=true;break;} q.push_back(y);}}}
  printf("%s states %zu\n",f?"REACH":par.size()>=lim?"LIMIT":"no",par.size()); if(f){u k=0;while(par[k].second>=0){printf(" ");for(int x:R[par[k].second])printf("%d",x);k=par[k].first;}puts("");} fflush(stdout);} }
