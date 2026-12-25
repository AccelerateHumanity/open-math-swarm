// PAIRWISE relaxation of Calbet's Conj 3.2: only require A_i cap B_j not inside C_i nor C_j (k in {i,j}).
// Max independent set by (1,2)-style tabu search on ground set [n].  usage: pairmis n a b iters seed
#include <bits/stdc++.h>
using namespace std; typedef long long ll;typedef unsigned U;
ll C(int n,int k){if(k<0||n<0||k>n)return 0;ll r=1;for(int i=1;i<=k;i++)r=r*(n-k+i)/i;return r;}
int main(int c,char**v){int n=atoi(v[1]),a=atoi(v[2]),b=atoi(v[3]);ll iters=atoll(v[4]);mt19937 R(atoi(v[5]));
 ll tg=0;for(int i=2;i<=min(a,b);i++)tg+=(1LL<<(i-2))*C(a+b-2*i,a-i);
 vector<U>A,B,K;for(U s=0;s<(1u<<n);s++)if(__builtin_popcount(s)==a)for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){U k=1u<<x|1u<<y;if((s&k)!=k)continue;U r=((1u<<n)-1)&~s;for(U t=r;;t=(t-1)&r){if(__builtin_popcount(t)==b-2){A.push_back(s);B.push_back(t|k);K.push_back(k);}if(!t)break;}}
 int V=A.size();vector<int>cost(V,0),pos(V,-1);vector<ll>tabu(V,0);vector<int>L;
 auto conf=[&](int i,int j){U p=A[i]&B[j],q=A[j]&B[i];return !(p&~K[i])||!(p&~K[j])||!(q&~K[i])||!(q&~K[j]);};
 vector<vector<int>>adj(V);for(int i=0;i<V;i++)for(int j=0;j<i;j++)if(conf(i,j)){adj[i].push_back(j);adj[j].push_back(i);}
 printf("V=%d deg=%zu target=%lld\n",V,adj[0].size(),tg);fflush(stdout);
 auto add=[&](int x){pos[x]=L.size();L.push_back(x);for(int y:adj[x])cost[y]++;};
 auto rem=[&](int x){int p=pos[x];L[p]=L.back();pos[L[p]]=p;L.pop_back();pos[x]=-1;for(int y:adj[x])cost[y]--;};
 size_t best=0;ll last=0;
 for(ll it=1;it<=iters;it++){int bc=1<<30,bi=-1,ct=0;for(int x=0;x<V;x++){if(pos[x]>=0||cost[x]>bc)continue;if(tabu[x]>it&&(ll)L.size()+1-cost[x]<=(ll)best)continue;if(cost[x]<bc){bc=cost[x];bi=x;ct=1;}else if(R()%++ct==0)bi=x;}
  if(bi<0)continue;for(int y:adj[bi])if(pos[y]>=0){rem(y);tabu[y]=it+7+R()%10;}add(bi);
  if(L.size()>best){best=L.size();last=it;if((ll)best>tg){printf("EXCESS %zu\n",best);for(int x:L)printf("%x/%x ",A[x],B[x]);puts("");fflush(stdout);}}
  if(it-last>iters/8){last=it;auto M=L;for(int y:M)if(R()%3==0){rem(y);tabu[y]=it+10;}}}
 printf("n=%d a=%d b=%d best=%zu target=%lld\n",n,a,b,best,tg);}
