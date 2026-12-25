// all 6-point apex structures whose 5-subsets all lie in a list of 5-types; canonical classes to stdout
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
struct Sys{int n;vector<array<int,3>>tr;int id[6][6][6];vector<vector<pair<int,array<int,4>>>>pm;
 Sys(int n):n(n){for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){int q=tr.size();tr.push_back({i,j,k});int a[3]={i,j,k};do id[a[0]][a[1]][a[2]]=q;while(next_permutation(a,a+3));}
  vector<int>p(n);iota(p.begin(),p.end(),0);do{vector<pair<int,array<int,4>>>m;for(auto&t:tr){int q=id[p[t[0]]][p[t[1]]][p[t[2]]];array<int,4>z;z[0]=0;for(int k=0;k<3;k++)for(int l=0;l<3;l++)if(tr[q][l]==p[t[k]])z[k+1]=l+1;m.push_back({q,z});}pm.push_back(m);}while(next_permutation(p.begin(),p.end()));}
 u64 app(const int*s,int g){u64 v=0;auto&m=pm[g];int nt=tr.size();for(int t=0;t<nt;t++)v|=(u64)m[t].second[s[t]]<<(2*(nt-1-m[t].first));return v;}
 void dec(u64 c,int*s){int nt=tr.size();for(int t=0;t<nt;t++)s[t]=(c>>(2*(nt-1-t)))&3;}};
int main(int c,char**v){Sys S5(5),S6(6);unordered_set<u64>L;vector<u64>reps;ifstream f(v[1]);string ln;while(getline(f,ln)){u64 k=stoull(ln);reps.push_back(k);int s[10];S5.dec(k,s);for(int g=0;g<120;g++)L.insert(S5.app(s,g));}
 fprintf(stderr,"labelled5 %zu\n",L.size());
 // index labelled 5-structs by their restriction to first four points
 auto low=[&](u64 k){int s[10];S5.dec(k,s);int r=0;for(int t=0;t<10;t++)if(S5.tr[t][2]<4)r=r*4+s[t];return r;};
 unordered_map<int,vector<u64>>ext;for(u64 k:L)ext[low(k)].push_back(k);
 unordered_set<u64>seen,out;long tot=0;
 // position lists: 5-subset omitting m, monotone -> labels keep relative index
 int pos[6][10];for(int m=0;m<6;m++){int V[5],q=0;for(int i=0;i<6;i++)if(i!=m)V[q++]=i;for(int t=0;t<10;t++)pos[m][t]=S6.id[V[S5.tr[t][0]]][V[S5.tr[t][1]]][V[S5.tr[t][2]]];}
 vector<int> E[10];
 for(u64 k:reps){int s[20];memset(s,0,sizeof s);int a[10];S5.dec(k,a);for(int t=0;t<10;t++)s[pos[5][t]]=a[t];
  for(u64 e:ext[low(k)]){int b[10];S5.dec(e,b);for(int t=0;t<10;t++)s[pos[4][t]]=b[t];
   int f4[4]={S6.id[0][4][5],S6.id[1][4][5],S6.id[2][4][5],S6.id[3][4][5]};
   auto ok=[&](int m){u64 x=0;for(int t=0;t<10;t++)x=x*4+s[pos[m][t]];return L.count(x)>0;};
   for(int x0=0;x0<4;x0++)for(int x1=0;x1<4;x1++)for(int x2=0;x2<4;x2++){s[f4[0]]=x0;s[f4[1]]=x1;s[f4[2]]=x2;if(!ok(3))continue;
    for(int x3=0;x3<4;x3++){s[f4[3]]=x3;if(!ok(2)||!ok(1)||!ok(0))continue;tot++;u64 raw=S6.app(s,0);if(seen.count(raw))continue;
     u64 best=~0ull;vector<u64>im(720);for(int g=0;g<720;g++){im[g]=S6.app(s,g);best=min(best,im[g]);}
     // remember only images extending a representative-type raw code
     seen.insert(raw);out.insert(best);}}}}
 fprintf(stderr,"ext total %ld classes6 %zu\n",tot,out.size());for(u64 k:out)printf("%llu\n",k);}
