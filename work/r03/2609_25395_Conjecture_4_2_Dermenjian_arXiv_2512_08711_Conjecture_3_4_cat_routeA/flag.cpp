// stdin: lines of roots (8-digit strings) = set A. For each J in list, tests whether the flag (w_j)_{j in J} descends to s_theta(..) by A-steps.
#include <bits/stdc++.h>
using namespace std; typedef array<int8_t,8> V; typedef unsigned long long u64;
int C[8][8]; vector<V> R; 
struct H{size_t operator()(const V&v)const{u64 x;memcpy(&x,&v,8);x*=0x9E3779B97F4A7C15ull;x^=x>>32;return x*0xD6E8FEB86659FD93ull;}};
struct Orb{vector<V> l;unordered_map<V,int,H> m;int tgt;};
Orb O[8];
int main(int c,char**v){ size_t cap=atoll(v[1]); vector<int> masks; for(int i=2;i<c;i++){int m=0;for(char*p=v[i];*p;p++)m|=1<<(*p-'1');masks.push_back(m);}
 int e[7][2]={{0,2},{2,3},{1,3},{3,4},{4,5},{5,6},{6,7}};for(int i=0;i<8;i++)C[i][i]=2;for(auto&p:e)C[p[0]][p[1]]=C[p[1]][p[0]]=-1;
 int all=0;for(int m:masks)all|=m; V th={2,3,4,6,5,4,3,2}; V fth={0,0,0,0,0,0,0,1};
 for(int o=0;o<8;o++)if(all>>o&1){V w{};w[o]=1;auto&q=O[o];q.m[w]=0;q.l.push_back(w);for(size_t k=0;k<q.l.size();k++)for(int i=0;i<8;i++)if(q.l[k][i]>0){V x=q.l[k];int p=x[i];for(int j=0;j<8;j++)x[j]-=p*C[i][j];if(!q.m.count(x)){q.m[x]=q.l.size();q.l.push_back(x);}}
  V t{};t[o]=1;for(int j=0;j<8;j++)t[j]-=th[o]*fth[j];q.tgt=q.m[t];}
 string line; int no=0; while(getline(cin,line)){ istringstream ss(line);string t;vector<V>A,FA;while(ss>>t){V r,f{};for(int i=0;i<8;i++)r[i]=t[i]-'0';for(int i=0;i<8;i++){int s=0;for(int j=0;j<8;j++)s+=r[j]*C[j][i];f[i]=s;}A.push_back(r);FA.push_back(f);}
  int na=A.size(); vector<int> D[8]; vector<char> co[8]; bool bad=false;
  for(int o=0;o<8;o++)if(all>>o&1){auto&q=O[o];int N=q.l.size();D[o].assign((size_t)N*na,-1);co[o].assign(N,0);
   for(int k=0;k<N;k++)for(int a=0;a<na;a++){int p=0;for(int i=0;i<8;i++)p+=q.l[k][i]*A[a][i];if(p<0)continue;V x=q.l[k];for(int i=0;i<8;i++)x[i]-=p*FA[a][i];D[o][(size_t)k*na+a]=p?q.m[x]:k;}
   // co-reach: ascend from target; order by reverse search
   vector<int> st{q.tgt};co[o][q.tgt]=1;while(!st.empty()){V x=q.l[st.back()];st.pop_back();for(int a=0;a<na;a++){int p=0;for(int i=0;i<8;i++)p+=x[i]*A[a][i];if(p<0){V y=x;for(int i=0;i<8;i++)y[i]-=p*FA[a][i];int z=q.m[y];if(!co[o][z]){co[o][z]=1;st.push_back(z);}}}}
   if(!co[o][0])bad=true;}
  printf("set %d size %d:",no++,na); if(bad){puts(" single orbit fails");continue;}
  for(int m:masks){vector<int>J;for(int o=0;o<8;o++)if(m>>o&1)J.push_back(o);int nj=J.size();
   typedef array<int,8> S; struct SH{size_t operator()(const S&s)const{u64 h=1;for(int x:s){h=(h^x)*0x9E3779B97F4A7C15ull;h^=h>>29;}return h;}};
   unordered_map<S,pair<S,int>,SH> par; S s{};S tg{};for(int i=0;i<nj;i++)tg[i]=O[J[i]].tgt; par[s]={s,-1};vector<S> st{s};bool ok=false,capd=false;
   while(!st.empty()){S x=st.back();st.pop_back();if(x==tg){ok=true;break;}if(par.size()>cap){capd=true;break;}
    for(int a=0;a<na;a++){S y{};bool g=true,mv=false;for(int i=0;i<nj;i++){int z=D[J[i]][(size_t)x[i]*na+a];if(z<0||!co[J[i]][z]){g=false;break;}if(z!=x[i])mv=true;y[i]=z;}if(g&&mv&&!par.count(y)){par[y]={x,a};st.push_back(y);}}}
   printf(" J=");for(int j:J)printf("%d",j+1);printf(":%s(%zu)",ok?"YES":capd?"cap":"no",par.size());
   if(ok&&nj==8){printf("\nPATH ");vector<int>p;for(S x=tg;par[x].second>=0;x=par[x].first)p.push_back(par[x].second);reverse(p.begin(),p.end());for(int a:p){for(int i=0;i<8;i++)printf("%d",A[a][i]);printf(" ");}}
   fflush(stdout);if(!ok&&!capd)break;}
  puts("");fflush(stdout);} }
