// exact search: does a finite abelian group G have a zero-sum-free k-subset?
// usage: zsfg timelimit k n1 n2 ... nr   (G = C_n1 x ... x C_nr, order <= 128)
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 B; typedef unsigned long long u64;
int n,K; string nm; B FULL; const B ONE=1;
int F[9]={0,1,3,5,8,13,19,24,24};
int pc(B x){return __builtin_popcountll((u64)x)+__builtin_popcountll((u64)(x>>64));}
int lo(B x){return (u64)x?__builtin_ctzll((u64)x):64+__builtin_ctzll((u64)(x>>64));}
int addt[128][128],neg_[128];
int R,md[8],w8[8]; B mk[8][129];
B tr(B s,int x){ for(int i=0;i<R;i++){int t=(x/w8[i])%md[i]; if(!t)continue; B m=mk[i][md[i]-t];
  s=((s&m)<<(t*w8[i]))|((s&~m)>>((md[i]-t)*w8[i]));} return s&FULL;}
int st[64]; u64 nodes=0; double t0,TL=1e18;
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
vector<vector<int>> Aut;
// S: subset sums including 0. cand: elements still allowed (not excluded, -x not in S)
B negset(B s){B r=0;while(s){int x=lo(s);s&=s-1;r|=ONE<<neg_[x];}return r;}
bool dfs(int d,B S,B cand){
 nodes++; if((nodes&0xfffff)==0&&now()-t0>TL){printf("%s n=%d k=%d TIMEOUT nodes=%llu\n",nm.c_str(),n,K,nodes);exit(3);}
 if(d==K)return true; int r=K-d;
 if(pc(S)-1+F[min(r,8)]+(r>8?r-8:0)>n-1)return false;
 while(pc(cand)>=r){int x=lo(cand);cand&=cand-1;
  B T=tr(S,x),S2=S|T; B nw=T&~S; B c2=cand&~negset(nw); st[d]=x;
  if(dfs(d+1,S2,c2))return true;}
 return false;}
bool sym(int d,B S,B cand,const vector<int>&stab){
 if(d==K)return true; if(stab.size()<=1||d>=4)return dfs(d,S,cand);
 // orbits of stab on cand (cand is stab-invariant)
 vector<pair<int,int>> orb; vector<B> os; B rem=cand;
 while(rem){int x=lo(rem);B o=0;for(int g:stab)o|=ONE<<Aut[g][x];rem&=~o;orb.push_back({-pc(o),x});os.push_back(o);}
 vector<int> ix(orb.size());iota(ix.begin(),ix.end(),0);sort(ix.begin(),ix.end(),[&](int p,int q){return orb[p]<orb[q];});
 for(int q:ix){int x=orb[q].second; if(pc(cand)<K-d)return false;
  vector<int> s2;for(int g:stab)if(Aut[g][x]==x)s2.push_back(g);
  B T=tr(S,x),S2=S|T;B c2=cand&~(ONE<<x)&~negset(S2);st[d]=x;
  if(sym(d+1,S2,c2,s2))return true; cand&=~os[q];}
 return false;}
int main(int v,char**w){TL=atof(w[1]);K=atoi(w[2]);R=v-3;n=1;t0=now();
 for(int i=R-1;i>=0;i--){md[i]=atoi(w[3+i]);w8[i]=n;n*=md[i];nm=string(w[3+i])+(i<R-1?"x":"")+nm;}
 assert(n<=128); FULL=n==128?~(B)0:(ONE<<n)-1;
 for(int x=0;x<n;x++)for(int y=0;y<n;y++){int z=0;for(int i=0;i<R;i++)z+=((x/w8[i]+y/w8[i])%md[i])*w8[i]; 
   // x/w8[i]+y/w8[i] is congruent mod md[i] to the sum of the i-th digits
   addt[x][y]=z;if(!z)neg_[x]=y;}
 for(int i=0;i<R;i++)for(int t=0;t<=md[i];t++){B m=0;for(int x=0;x<n;x++)if((x/w8[i])%md[i]<t)m|=ONE<<x;mk[i][t]=m;}
 for(int x=0;x<n;x++){B s=((B)0x9e3779b97f4a7c15ULL<<64|0x123456789abcdefULL)&FULL;B r=0;for(int y=0;y<n;y++)if(s>>y&1)r|=ONE<<addt[y][x];assert(r==tr(s,x));}
 // automorphisms fixing the first `fix` generators (a subgroup of Aut G); fix minimal with <=20000 elements
 for(int fix=0;fix<=R;fix++){ Aut.clear(); bool big=false;
  vector<int> img(R);
  function<void(int,vector<int>)> rec=[&](int i,vector<int> p){ // p: images of the elements spanned by generators <i
    if(big)return;
    if(i==R){Aut.push_back(p);if(Aut.size()>20000)big=true;return;}
    for(int x=0;x<n;x++){ if(i<fix&&x!=w8[i]%n)continue; int m=0,y=0;do{y=addt[y][x];m++;}while(y); if(m!=md[i])continue;
     vector<int> q(n,-1);B im=0;bool ok=true;
     for(int e=0;e<n&&ok;e++)if(p[e]>=0){int z=p[e];for(int j=0;j<md[i];j++){if(im>>z&1){ok=false;break;}im|=ONE<<z;q[e+j*w8[i]]=z;z=addt[z][x];}}
     if(ok)rec(i+1,q);} };
  vector<int> p0(n,-1);p0[0]=0;rec(0,p0); if(!big)break; }
 vector<int> all(Aut.size());iota(all.begin(),all.end(),0);
 bool ok=sym(0,1,FULL&~ONE,all);
 printf("%s n=%d k=%d %s nodes=%llu aut=%zu t=%.1f",nm.c_str(),n,K,ok?"FOUND":"none",nodes,Aut.size(),now()-t0);
 if(ok){printf(" :");for(int i=0;i<K;i++){printf(" (");for(int j=0;j<R;j++)printf(j?",%d":"%d",(st[i]/w8[j])%md[j]);printf(")");}}
 puts("");}
