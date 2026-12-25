// own solver, (1:2) clique game. memo at Alice-to-move positions; key = an actual relabelled copy, so sound.
#include <bits/stdc++.h>
using namespace std; typedef uint32_t W; typedef uint64_t U;
int n,m,id[9][9],A[40],B[40]; W full; vector<array<int,2>> dummy; vector<pair<W,int>> cq; unordered_map<U,char> memo;
int om(W g){for(auto&c:cq)if((c.first&g)==c.first)return c.second;return 1;}
U key(W r,W b){ int c[9][9]={};for(int e=0;e<m;e++){int x=r>>e&1?1:b>>e&1?2:0;c[A[e]][B[e]]=c[B[e]][A[e]]=x;}
 U h[9];for(int i=0;i<n;i++)h[i]=1; const U K[3]={0x9E3779B97F4A7C15ULL,0xC2B2AE3D27D4EB4FULL,0x165667B19E3779F9ULL};
 auto ref=[&]{for(int z=0;z<3;z++){U q[9];for(int i=0;i<n;i++){U s=h[i]*7;for(int j=0;j<n;j++)if(i!=j){U t=(h[j]^K[c[i][j]])*0xff51afd7ed558ccdULL;t^=t>>31;s+=t*t+t;}q[i]=s;}copy(q,q+n,h);}};
 ref(); // individualise the first tied vertex repeatedly (label may split classes: harmless)
 for(int it=0;it<n;it++){ int o[9];iota(o,o+n,0);sort(o,o+n,[&](int x,int y){return h[x]<h[y];});int f=-1;for(int i=0;i+1<n;i++)if(h[o[i]]==h[o[i+1]]){f=o[i];break;} if(f<0)break; h[f]=h[f]*31+17+it; ref();}
 int o[9],pos[9];iota(o,o+n,0);sort(o,o+n,[&](int x,int y){return h[x]<h[y];});for(int i=0;i<n;i++)pos[o[i]]=i;
 W R=0,L=0;for(int e=0;e<m;e++){int x=id[pos[A[e]]][pos[B[e]]];if(r>>e&1)R|=1u<<x;if(b>>e&1)L|=1u<<x;} return (U)L<<32|R;}
int quick(W r,W b){ if(om(b)>om(full&~b))return 0; if(om(r)>=om(full&~r))return 1; return -1;} // 1 = Alice
bool alice(W r,W b);
double pot(W r,W b,int e){double s=0;for(auto&c:cq)if(c.first>>e&1){ if(!(c.first&b))s+=pow(3.,c.second*1.0-__builtin_popcount(c.first&~r)); if(!(c.first&r))s+=pow(2.,c.second*1.0-__builtin_popcount(c.first&~b));}return s;}
bool bob(W r,W b){ int q=quick(r,b);if(q>=0)return q; W f=full&~(r|b);int k=__builtin_popcount(f);
 if(k<=2)return om(r)>=om(b|f);
 vector<pair<double,int>> v;for(int e=0;e<m;e++)if(f>>e&1)v.push_back({-pot(r,b,e),e});sort(v.begin(),v.end());
 vector<pair<double,W>> mv;for(int i=0;i<k;i++)for(int j=0;j<i;j++)mv.push_back({v[i].first+v[j].first,1u<<v[i].second|1u<<v[j].second});sort(mv.begin(),mv.end());
 for(auto&x:mv)if(!alice(r,b|x.second))return false; return true;}
bool alice(W r,W b){ int q=quick(r,b);if(q>=0)return q; U k=key(r,b);auto it=memo.find(k);if(it!=memo.end())return it->second;
 r=(W)k;b=k>>32;W f=full&~(r|b);vector<pair<double,int>> v;for(int e=0;e<m;e++)if(f>>e&1)v.push_back({-pot(r,b,e),e});sort(v.begin(),v.end());
 bool w=false;for(auto&x:v)if(bob(r|1u<<x.second,b)){w=true;break;} memo[k]=w;return w;}
int main(int c,char**a){n=atoi(a[1]);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){A[m]=i;B[m]=j;id[i][j]=id[j][i]=m++;}full=(1u<<m)-1;
 for(int s=0;s<1<<n;s++){int k=__builtin_popcount(s);if(k<2)continue;W g=0;for(int e=0;e<m;e++)if(s>>A[e]&1&&s>>B[e]&1)g|=1u<<e;cq.push_back({g,k});}
 stable_sort(cq.begin(),cq.end(),[](auto&x,auto&y){return x.second>y.second;});
 bool w=alice(0,0);printf("n=%d AliceWins=%d memo=%zu\n",n,w,memo.size());}
