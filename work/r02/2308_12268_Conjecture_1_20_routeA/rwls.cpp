// Row-weighting local search for minimum hitting sets of all copies of P^(m) in K_n^(r).
// usage: rwls r m n word seconds seed   prints best size found, conjectured minimum, and the set if smaller
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
ll C(ll n,ll k){if(n<k||n<0)return 0;ll x=1;for(ll i=1;i<=k;i++)x=x*(n-k+i)/i;return x;}
int main(int c,char**v){int r=atoi(v[1]),m=atoi(v[2]),n=atoi(v[3]);string w=v[4];double tl=atof(v[5]);mt19937 g(atoi(v[6]));
 map<vector<int>,int> id;vector<vector<int>> es;vector<int> S(r*m);iota(S.begin(),S.end(),0);vector<int> rows;
 while(1){for(int j=0;j<m;j++){vector<int> e(r);for(int i=0;i<r;i++)e[i]=S[i*m+(w[i]=='0'?j:m-1-j)];auto it=id.find(e);int k;if(it==id.end()){k=es.size();id[e]=k;es.push_back(e);}else k=it->second;rows.push_back(k);}
  int i=r*m-1;while(i>=0&&S[i]==n-r*m+i)i--;if(i<0)break;S[i]++;for(int j=i+1;j<r*m;j++)S[j]=S[j-1]+1;}
 int R=rows.size()/m,N=es.size();vector<vector<int>> col(N);for(int i=0;i<(int)rows.size();i++)col[rows[i]].push_back(i/m);
 ll T=C(n-r*(m-1),r);vector<char> in(N,0);vector<int> cov(R,0),wt(R,1);vector<ll> sc(N,0);vector<ll> ts(N,0);vector<int> unc,pos(R);
 for(int i=0;i<R;i++){pos[i]=i;unc.push_back(i);}for(int e=0;e<N;e++)sc[e]=col[e].size();
 vector<int> sol; // members
 vector<int> sp(N,-1);
 auto add=[&](int e){in[e]=1;sp[e]=sol.size();sol.push_back(e);sc[e]=-sc[e];for(int q:col[e]){cov[q]++;if(cov[q]==1){for(int t=0;t<m;t++){int f=rows[q*m+t];if(f!=e)sc[f]-=wt[q];}int l=unc.back();unc[pos[q]]=l;pos[l]=pos[q];unc.pop_back();}else if(cov[q]==2){for(int t=0;t<m;t++){int f=rows[q*m+t];if(f!=e&&in[f]){sc[f]+=wt[q];break;}}}}};
 auto rem=[&](int e){in[e]=0;int l=sol.back();sol[sp[e]]=l;sp[l]=sp[e];sol.pop_back();sp[e]=-1;sc[e]=-sc[e];for(int q:col[e]){cov[q]--;if(cov[q]==0){for(int t=0;t<m;t++){int f=rows[q*m+t];if(f!=e)sc[f]+=wt[q];}pos[q]=unc.size();unc.push_back(q);}else if(cov[q]==1){for(int t=0;t<m;t++){int f=rows[q*m+t];if(f!=e&&in[f]){sc[f]-=wt[q];break;}}}}};
 while(!unc.empty()){ll b=-1;int be=-1,ct=0;for(int e=0;e<N;e++)if(!in[e]){if(sc[e]>b){b=sc[e];be=e;ct=1;}else if(sc[e]==b&&g()%++ct==0)be=e;}add(be);}
 vector<int> best=sol;auto t0=chrono::steady_clock::now();ll it=0;int tabu=-1;
 auto pick=[&](){int be=sol[0]==tabu&&sol.size()>1?sol[1]:sol[0];for(int e:sol)if(e!=tabu&&(sc[e]>sc[be]||(sc[e]==sc[be]&&ts[e]<ts[be])))be=e;return be;};
 double tb=0;
 while(1){it++;if(it%256==0&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>tl)break;
  if(unc.empty()){best=sol;tb=chrono::duration<double>(chrono::steady_clock::now()-t0).count();if((ll)best.size()<T)break;int e=pick();rem(e);ts[e]=it;continue;}
  int e=pick();rem(e);ts[e]=it;int q=unc[g()%unc.size()];int be=-1;for(int t=0;t<m;t++){int f=rows[q*m+t];if(f==e&&m>1)continue;if(be<0||sc[f]>sc[be]||(sc[f]==sc[be]&&ts[f]<ts[be]))be=f;}
  add(be);ts[be]=it;tabu=be;for(int q:unc){wt[q]++;for(int t=0;t<m;t++)sc[rows[q*m+t]]++;}}
 printf("%d %d %d %s best %zu conj %lld (%.1fs, %lld it)%s\n",r,m,n,v[4],best.size(),T,tb,it,(ll)best.size()<T?" *** BEATS":"");
 if((ll)best.size()<T){for(int e:best){for(int x:es[e])printf("%d ",x+1);printf("; ");}puts("");}}
