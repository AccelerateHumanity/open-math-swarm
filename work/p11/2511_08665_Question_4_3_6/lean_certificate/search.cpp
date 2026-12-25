#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned long long ull;
mt19937_64 rng;
int n,k; int gm[12]; // gm[v] = earlier nbrs mask list
vector<int> en[12]; int hm[12]; int as[12],oc[12]; ll nodes,lim; map<ull,ll> cnt; int zeros;
void rec(int v){ if(nodes>lim)return; if(v==n){ int c[13]={0}; for(int i=0;i<k;i++)c[oc[i]]++; ull h=0; for(int i=12;i>=1;i--)h=h*16+c[i]; cnt[h]++; return;}
 int al=(1<<k)-1; for(int u:en[v]) al&=hm[as[u]];
 for(int w=0;w<k;w++) if(al>>w&1){ int z=zeros-(oc[w]==0); if(z>n-v-1)continue; nodes++; int sv=zeros; zeros=z; as[v]=w; oc[w]++; rec(v+1); oc[w]--; zeros=sv; } }
const ll P=1000000007; ll pw(ll a,ll e){ll r=1;for(a%=P;e;e>>=1,a=a*a%P)if(e&1)r=r*a%P;return r;}
vector<ull> parts[13]; // by length
void gen(int rem,int mx,int len,ull h){ if(!rem){parts[len].push_back(h);return;} for(int i=min(rem,mx);i>=1;i--) gen(rem-i,i,len+1,h+(1ull<<(4*(i-1)))); }
vector<vector<int>> pool[12]; // hm vectors
struct R{ll cost; vector<int> h;};
void buildpool(int kk){ int e=kk*(kk+1)/2; vector<pair<int,int>> pr; for(int i=0;i<kk;i++)for(int j=i;j<kk;j++)pr.push_back({i,j});
 vector<char> seen(1<<e,0); vector<int> p(kk); vector<vector<int>> pe; iota(p.begin(),p.end(),0); map<pair<int,int>,int> id; for(int i=0;i<e;i++)id[pr[i]]=i;
 do{ vector<int> q(e); for(int i=0;i<e;i++){int a=p[pr[i].first],b=p[pr[i].second]; if(a>b)swap(a,b); q[i]=id[{a,b}];} pe.push_back(q);}while(next_permutation(p.begin(),p.end()));
 for(int m=0;m<(1<<e);m++) if(!seen[m]){ for(auto&q:pe){int r=0; for(int i=0;i<e;i++)if(m>>i&1)r|=1<<q[i]; seen[r]=1;} vector<int> h(kk,0); for(int i=0;i<e;i++)if(m>>i&1){h[pr[i].first]|=1<<pr[i].second;h[pr[i].second]|=1<<pr[i].first;} pool[kk].push_back(h);} }
ll solve(int kk,ll L,int samples,vector<R>&out){ k=kk; auto&pt=parts[k]; int p=pt.size(); vector<pair<ll,pair<vector<int>,vector<ll>>>> c;
 auto tryh=[&](const vector<int>&h){ for(int i=0;i<k;i++)hm[i]=h[i]; nodes=0;lim=L;cnt.clear();zeros=k;memset(oc,0,sizeof oc); rec(0); if(nodes>lim)return; vector<ll> v(p); bool nz=false; for(int i=0;i<p;i++){auto it=cnt.find(pt[i]); v[i]=it==cnt.end()?0:it->second; nz|=v[i]!=0;} if(nz)c.push_back({nodes,{h,v}}); };
 if(k<=5) for(auto&h:pool[k]) tryh(h);
 else for(int s=0;s<samples;s++){ vector<int> h(k,0);
   if(rng()%4){ // quotient of G plus few extra edges
     vector<int> im(n); while(1){ int m=0; for(int i=0;i<n;i++){im[i]=rng()%k;} if(k>=n-2){ // bias
         vector<int> q(n); iota(q.begin(),q.end(),0); shuffle(q.begin(),q.end(),rng); for(int i=0;i<k;i++)im[q[i]]=i; }
        for(int i=0;i<n;i++)m|=1<<im[i]; if(m==(1<<k)-1)break; }
     for(int v=0;v<n;v++)for(int u:en[v]){h[im[u]]|=1<<im[v];h[im[v]]|=1<<im[u];}
     int ex=rng()%3; if(rng()%2)ex=0; while(ex--){int a=rng()%k,b=rng()%k;h[a]|=1<<b;h[b]|=1<<a;}
   } else { int e=1+rng()%(2*k); while(e--){int a=rng()%k,b=rng()%k;h[a]|=1<<b;h[b]|=1<<a;} }
   tryh(h); }
 stable_sort(c.begin(),c.end(),[](auto&a,auto&b){return a.first<b.first;});
 vector<vector<ll>> B; vector<int> pv; ll tot=0; for(auto&x:c){ auto v=x.second.second; for(auto&t:v)t%=P; for(size_t i=0;i<B.size();i++){ll f=v[pv[i]]; if(f)for(int j=0;j<p;j++)v[j]=(v[j]+(P-f)*B[i][j])%P;} int q=-1; for(int j=0;j<p;j++)if(v[j]){q=j;break;} if(q<0)continue; ll iv=pw(v[q],P-2); for(auto&t:v)t=t*iv%P; B.push_back(v);pv.push_back(q); tot+=x.first; out.push_back({x.first,x.second.first}); if((int)B.size()==p)return tot; }
 return -1; }
int main(int c,char**v){ n=atoi(v[1]); rng.seed(atoi(v[2])); double T=atof(v[3]); ll L=atoll(v[4]); gen(n,n,0,0); for(int kk=1;kk<=5;kk++)buildpool(kk);
 ll best=1e18; auto t0=chrono::steady_clock::now();
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){ int m=1+rng()%4; int s=n-m; int a=1+rng()%(s-1); for(int i=0;i<12;i++)en[i].clear();
  // random bipartite, sides random
  vector<int> side(s); for(int i=0;i<s;i++)side[i]=i<a; shuffle(side.begin(),side.end(),rng); double pr=0.15+0.85*(rng()%1000)/1000.0; if(rng()%8==0)pr=1; bool ok=true; vector<int>deg(s,0);
  vector<vector<int>> adj(s,vector<int>(s,0)); for(int i=0;i<s;i++)for(int j=0;j<i;j++)if(side[i]!=side[j]&&(rng()%1000)/1000.0<pr){adj[i][j]=adj[j][i]=1;deg[i]++;deg[j]++;}
  for(int i=0;i<s;i++)if(!deg[i])ok=false; if(!ok)continue;
  // order greedily: next vertex most earlier nbrs
  vector<int> ord; vector<char> us(s,0); for(int i=0;i<s;i++){int b=-1,bs=-1; for(int j=0;j<s;j++)if(!us[j]){int e=0;for(int u:ord)e+=adj[u][j]; int sc=e*100+deg[j]; if(sc>bs){bs=sc;b=j;}} us[b]=1;ord.push_back(b);}
  for(int i=0;i<s;i++)for(int j=0;j<i;j++)if(adj[ord[i]][ord[j]])en[i].push_back(j);
  vector<vector<R>> rs(n+1); ll tot=0; for(int kk=1;kk<=n;kk++){ int smp=kk==6?3000:kk<=8?1500:400; ll r=solve(kk,L,smp,rs[kk]); if(r<0){tot=-kk;break;} tot+=r; if(tot>=best)break; }
  if(tot<0||tot>=best)continue; best=tot; printf("n=%d best %lld m=%d G:",n,best,m); for(int i=0;i<n;i++)for(int u:en[i])printf(" %d-%d",u,i); puts(""); 
  for(int kk=1;kk<=n;kk++){ for(auto&r:rs[kk]){ printf("H %d %lld",kk,r.cost); for(int i=0;i<kk;i++)printf(" %d",r.h[i]); puts("");} } puts("END"); fflush(stdout);
 } }
