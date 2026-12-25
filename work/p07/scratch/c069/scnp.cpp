// random search for new minimal bad permutations. usage: scnp seconds seed blocks...
#include <bits/stdc++.h>
using namespace std; typedef vector<signed char> P; int n;
bool rec(const P&w,const P&p,int k,int from,int*ch){int m=p.size(); if(k==m)return true; for(int i=from;i<=n-(m-k);i++){bool ok=true; for(int j=0;j<k;j++)if((w[ch[j]]<w[i])!=(p[j]<p[k])){ok=false;break;} if(ok){ch[k]=i;if(rec(w,p,k+1,i+1,ch))return true;}} return false;}
bool has(const P&w,const P&p){int ch[16];return rec(w,p,0,0,ch);}
vector<P> pats={{4,2,3,1},{5,4,1,6,3,2},{5,2,7,6,1,4,3},{5,4,7,2,1,6,3},{5,4,8,2,1,10,9,3,7,6},{5,4,8,2,10,1,9,3,7,6},{6,4,8,2,1,10,9,3,7,5},{6,4,8,2,10,1,9,3,7,5}};
void covers(const P&u,vector<pair<int,int>>&c){c.clear();for(int a=0;a<n;a++){int lim=127;for(int b=a+1;b<n;b++)if(u[b]>u[a]&&u[b]<lim){c.push_back({a,b});lim=u[b];}}}
bool leq(const P&u,const P&w){ // r_u[i][j]=#{a<=i:u(a)>=j} <= r_w
  int d[20]={0}; for(int i=0;i<n;i++){ for(int j=1;j<=u[i];j++)d[j]--; for(int j=1;j<=w[i];j++)d[j]++; for(int j=1;j<=n;j++)if(d[j]<0)return false;} return true;}
size_t CAP=300000;
int bad(const P&u,const P&w,int len){ // 1 bad 0 good -1 too large
  struct S{vector<short> m;int tot;}; map<P,S> cur; int NW=(n-1)*n/2; cur[u]={vector<short>(NW,0),0}; vector<pair<int,int>> c; size_t T=0;
  auto idx=[&](int i,int j){return j*(j+1)/2+i;}; // window i..j
  for(int s=0;s<len;s++){map<P,S> nx; for(auto&kv:cur){covers(kv.first,c); for(auto&e:c){P v=kv.first;swap(v[e.first],v[e.second]); if(!leq(v,w))continue; auto it=nx.find(v); if(it==nx.end()){it=nx.insert({v,{vector<short>(NW,999),1<<29}}).first; if(++T>CAP)return -1;}
        S&t=it->second; int cnt=0; for(int j=0;j<n-1;j++)for(int i=0;i<=j;i++){int in=(i<=e.first&&e.second-1<=j); cnt+=in; short z=kv.second.m[idx(i,j)]+in; if(z<t.m[idx(i,j)])t.m[idx(i,j)]=z;} t.tot=min(t.tot,kv.second.tot+cnt);}} cur.swap(nx);}
  if(cur.empty())return 0; S&t=cur.begin()->second; int s=0; for(int x:t.m)s+=x; return t.tot>s;}
int main(int c,char**v){double T=atof(v[1]); mt19937_64 R(atoi(v[2])); vector<int> B; for(int i=3;i<c;i++)B.push_back(atoi(v[i]));
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  { n=6; assert(bad({2,1,4,3,6,5},{5,4,1,6,3,2},7)==1); n=4; assert(bad({1,3,2,4},{4,2,3,1},4)==1); n=3; assert(bad({2,1,3},{3,2,1},2)==0); n=10; assert(bad({3,2,1,7,6,5,4,10,9,8},{5,4,8,2,10,1,9,3,7,6},10)==1);}
  P u; int base=0; for(int b:B){for(int i=b;i>=1;i--)u.push_back(base+i);base+=b;} n=base; if(n==0)return 0;
  long tr=0,te=0,bg=0,kn=0; set<P> done; vector<pair<int,int>> cv; int maxl=n+4;
  while(el()<T){ P w=u; int l=0; int L=6+R()%(maxl-5); tr++; bool ok=true; for(;l<L;l++){covers(w,cv); // require touching: prefer
      if(cv.empty()){ok=false;break;} auto e=cv[R()%cv.size()]; swap(w[e.first],w[e.second]); if(has(w,pats[0])&&R()%3){ok=false;break;}}
    if(!ok)continue; if(has(w,pats[0]))continue; 
    // indecomposable
    int mx=0;bool ind=true;for(int i=0;i<n-1;i++){mx=max<int>(mx,w[i]);if(mx==i+1)ind=false;} if(!ind)continue;
    bool k=false; for(size_t i=1;i<pats.size()&&!k;i++)if((int)pats[i].size()<=n&&has(w,pats[i]))k=true; 
    if(k){ kn++; bool isp=false; for(auto&p:pats)if(p==w)isp=true; if(!isp)continue;}
    if(!done.insert(w).second)continue; int b=bad(u,w,l); te++; if(b<0)bg++; if(b==1){printf("BAD n=%d len=%d w=",n,l);for(int x:w)printf("%d ",x);printf(" known=%d\n",(int)k);fflush(stdout);} }
  printf("blocks n=%d tries=%ld tested=%ld toolarge=%ld containknown=%ld\n",n,tr,te,bg,kn);}
