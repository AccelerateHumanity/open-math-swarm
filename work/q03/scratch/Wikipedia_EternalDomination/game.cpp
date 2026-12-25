// attacker search on G[]H with m guards. win(D,d): attacker forces an unanswerable attack within d attacks after state D
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 B;
int N,m;vector<vector<int>>A;B nb[128];
struct Hs{size_t operator()(const B&b)const{unsigned long long x=(unsigned long long)b*0x9E3779B97F4A7C15ull^((unsigned long long)(b>>64)*0xC2B2AE3D27D4EB4Full);return x^x>>29;}};
unordered_map<B,pair<int8_t,int8_t>,Hs> M; // win depth (min known), lose depth (max known)
int pc(B x){return __builtin_popcountll(x)+__builtin_popcountll(x>>64);}
int lo(B x){return (unsigned long long)x?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
long nodes=0;
bool win(B D,int d){ if(d<=0)return false; auto it=M.find(D); if(it!=M.end()){if(it->second.first<=d)return true;if(it->second.second>=d)return false;}
 nodes++; vector<pair<int,int>>o;for(int v=0;v<N;v++)if(!(D>>v&1)){int k=pc(nb[v]&D);if(!k){M[D]={1,0};return true;}o.push_back({k,v});}
 bool r=false; if(d>1){sort(o.begin(),o.end());for(auto[k,v]:o){B R=nb[v]&D;bool all=true;while(R){int u=lo(R);R&=R-1;if(!win((D^((B)1<<u))|((B)1<<v),d-1)){all=false;break;}}if(all){r=true;break;}}}
 auto&e=M.try_emplace(D,make_pair((int8_t)100,(int8_t)0)).first->second; if(r)e.first=min<int>(e.first,d);else e.second=max<int>(e.second,d); return r;}
vector<vector<int>> dec(string s,int&n){n=s[0]-63;vector<vector<int>>a(n);int k=0;for(int j=1;j<n;j++)for(int q=0;q<j;q++,k++)if((s[1+k/6]-63)>>(5-k%6)&1)a[j].push_back(q),a[q].push_back(j);return a;}
int main(int c,char**v){int g,h;auto G=dec(v[1],g),H=dec(v[2],h);m=atoi(v[3]);int maxd=atoi(v[4]);mt19937 rng(atoi(v[5]));N=g*h;A.resize(N);
 for(int i=0;i<g;i++)for(int j=0;j<h;j++){for(int q:G[i])A[i*h+j].push_back(q*h+j);for(int q:H[j])A[i*h+j].push_back(i*h+q);}
 for(int x=0;x<N;x++){nb[x]=0;for(int y:A[x])nb[x]|=(B)1<<y;}
 // random independent set of size m by plateau search
 vector<int>t(N,0);B I=0;for(int it=1;pc(I)<m;it++){int bc=99,n=0,p=-1;for(int x=0;x<N;x++)if(!(I>>x&1)&&(t[x]<it||!(nb[x]&I))){int k=pc(nb[x]&I);if(k<bc)bc=k,n=0;if(k==bc&&rng()%++n==0)p=x;}if(p<0)continue;B R=nb[p]&I;while(R){int u=lo(R);R&=R-1;t[u]=it+5+rng()%8;}I=(I&~nb[p])|(B)1<<p;}
 for(int i=0;i<g;i++){for(int j=0;j<h;j++)putchar(I>>(i*h+j)&1?'#':'.');puts("");}
 for(int d=1;d<=maxd;d++){bool w=win(I,d);printf("depth %d %s nodes %ld table %zu\n",d,w?"ATTACKER WINS":"-",nodes,M.size());fflush(stdout);if(w||M.size()>40000000)break;}}
