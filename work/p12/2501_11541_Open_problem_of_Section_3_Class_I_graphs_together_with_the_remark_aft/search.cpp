// reads graph6 lines; for each graph with k=Delta: multi-source reverse search from proper colourings.
// prints graphs that are Class I and have colourings that cannot reach a proper one.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long ull;
int main(int c,char**v){ double cap=c>1?atof(v[1]):3e8; string s; long ng=0,ncl1=0,skip=0,bad=0;
 while(getline(cin,s)){ int n=s[0]-63; vector<pair<int,int>>E; int b=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++,b++) if(((s[1+b/6]-63)>>(5-b%6))&1)E.push_back({i,j});
  int m=E.size(); vector<int>deg(n,0); for(auto&e:E)deg[e.first]++,deg[e.second]++; int k=*max_element(deg.begin(),deg.end());
  // order edges so that edges at a max-degree vertex come last
  int mv=max_element(deg.begin(),deg.end())-deg.begin();
  ng++; if(pow(k,m)>cap){skip++;continue;}
  ull N=1; vector<ull>P(m+1); for(int i=0;i<m;i++){P[i]=N;N*=k;} P[m]=N;
  vector<vector<int>>adj(m); for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(i!=j&&(E[i].first==E[j].first||E[i].first==E[j].second||E[i].second==E[j].first||E[i].second==E[j].second))adj[i].push_back(j);
  vector<ull>vis((N+63)/64,0); vector<uint32_t> st; vector<int>x(m);
  // proper colourings by backtracking
  ull cnt=0; function<void(int,ull)>f=[&](int i,ull code){ if(i==m){vis[code>>6]|=1ull<<(code&63);st.push_back(code);cnt++;return;}
   for(int a=0;a<k;a++){bool ok=true;for(int j:adj[i])if(j<i&&x[j]==a)ok=false; if(ok){x[i]=a;f(i+1,code+a*P[i]);}}}; f(0,0);
  if(!cnt)continue; ncl1++;
  while(!st.empty()){ ull q=st.back();st.pop_back(); ull t=q; for(int i=0;i<m;i++){x[i]=t%k;t/=k;}
   for(int i=0;i<m;i++){ int d[16]={0}; for(int j:adj[i])d[x[j]]++;
    for(int a=0;a<k;a++)if(a!=x[i]&&d[a]>=d[x[i]]){ ull r=q+((long long)a-x[i])*(long long)P[i]; if(!(vis[r>>6]>>(r&63)&1)){vis[r>>6]|=1ull<<(r&63);st.push_back(r);cnt++;}}}}
  if(cnt<N){bad++; ull r=0;int best=1e9;ull br=0; for(r=0;r<N;r++)if(!(vis[r>>6]>>(r&63)&1)){ull t=r;for(int i=0;i<m;i++){x[i]=t%k;t/=k;} int p=0;for(int i=0;i<m;i++)for(int j:adj[i])if(j<i&&x[j]==x[i])p++; if(p<best){best=p;br=r;}}
   printf("TRAP %s n=%d m=%d D=%d unreached=%llu/%llu minpsi=%d :",s.c_str(),n,m,k,N-cnt,N,best); ull t=br;for(int i=0;i<m;i++){printf(" %d-%d:%llu",E[i].first,E[i].second,t%k);t/=k;} puts("");fflush(stdout);}
 }
 fprintf(stderr,"graphs %ld class1 %ld skipped(size) %ld bad %ld\n",ng,ncl1,skip,bad);}
