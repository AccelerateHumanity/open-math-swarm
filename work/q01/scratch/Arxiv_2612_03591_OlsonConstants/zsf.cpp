// exact search: does G=C_a x C_b x C_c (order<=128) have a zero-sum-free k-subset?
// usage: zsf a b c k [timelimit]
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 B; typedef unsigned long long u64;
int a,b,c,n,K; B FULL; const B ONE=1;
int F[9]={0,1,3,5,8,13,19,24,24};
int pc(B x){return __builtin_popcountll((u64)x)+__builtin_popcountll((u64)(x>>64));}
int lo(B x){return (u64)x?__builtin_ctzll((u64)x):64+__builtin_ctzll((u64)(x>>64));}
int id(int i,int j,int l){return (i*b+j)*c+l;}
int addt[128][128],neg_[128];
B mC[128],mBC[128]; // masks: elements whose coord < threshold
B tr(B s,int x){int l=x%c,j=(x/c)%b,i=x/c/b;
 if(l){B m=mC[c-l]; s=((s&m)<<l)|((s&~m)>>(c-l));}
 if(j){B m=mBC[b-j]; s=((s&m)<<(j*c))|((s&~m)>>((b-j)*c));}
 if(i){int bc=b*c; s=((s<<(i*bc))|(s>>((a-i)*bc)))&FULL;}
 return s;}
int st[64]; u64 nodes=0; double t0,TL=1e18;
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
vector<vector<int>> Aut;
// S: subset sums including 0. cand: elements still allowed (not excluded, -x not in S)
B negset(B s){B r=0;while(s){int x=lo(s);s&=s-1;r|=ONE<<neg_[x];}return r;}
bool dfs(int d,B S,B cand){
 nodes++; if((nodes&0xfffff)==0&&now()-t0>TL){printf("TIMEOUT a=%d b=%d c=%d k=%d nodes=%llu\n",a,b,c,K,nodes);exit(3);}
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
int main(int v,char**w){a=atoi(w[1]);b=atoi(w[2]);c=atoi(w[3]);K=atoi(w[4]);if(v>5)TL=atof(w[5]);t0=now();n=a*b*c;
 FULL=n==128?~(B)0:(ONE<<n)-1;
 auto ad=[&](int x,int y){return id((x/c/b+y/c/b)%a,((x/c)%b+(y/c)%b)%b,(x%c+y%c)%c);};
 for(int x=0;x<n;x++)for(int y=0;y<n;y++){addt[x][y]=ad(x,y);if(!addt[x][y])neg_[x]=y;}
 for(int t=0;t<=c;t++){B m=0;for(int x=0;x<n;x++)if(x%c<t)m|=ONE<<x;mC[t]=m;}
 for(int t=0;t<=b;t++){B m=0;for(int x=0;x<n;x++)if((x/c)%b<t)m|=ONE<<x;mBC[t]=m;}
 for(int x=0;x<n;x++){B s=0x123456789abcdefULL;s&=FULL;B r=0;for(int y=0;y<n;y++)if(s>>y&1)r|=ONE<<addt[y][x];assert(r==tr(s,x));}
 auto mul=[&](int m,int x){int r=0;while(m--)r=addt[r][x];return r;};
 // automorphisms: images of generators e1,e2,e3
 int e1=a>1?id(1,0,0):0,e2=b>1?id(0,1,0):0,e3=id(0,0,1%c);
 vector<int>g1,g2,g3;for(int x=0;x<n;x++){if(!mul(a,x)&&(a>1||!x))g1.push_back(x);if(!mul(b,x)&&(b>1||!x))g2.push_back(x);if(!mul(c,x)&&(c>1||!x))g3.push_back(x);}
 for(int x:g1)for(int y:g2)for(int z:g3){ if(Aut.size()>=20000)break; vector<int>p(n);B im=0;
  for(int i=0,p1=0;i<a;i++,p1=addt[p1][x])for(int j=0,p2=p1;j<b;j++,p2=addt[p2][y])for(int l=0,p3=p2;l<c;l++,p3=addt[p3][z]){p[id(i,j,l)]=p3;im|=ONE<<p3;}
  if(im==FULL)Aut.push_back(p);}
 vector<int> all; if(Aut.size()<20000){all.resize(Aut.size());iota(all.begin(),all.end(),0);}else {fprintf(stderr,"aut truncated: no symmetry\n");}
 bool ok=all.empty()?dfs(0,1,FULL&~ONE):sym(0,1,FULL&~ONE,all);
 printf("%d x %d x %d n=%d k=%d %s nodes=%llu t=%.1f",a,b,c,n,K,ok?"FOUND":"none",nodes,now()-t0);
 if(ok){printf(" :");for(int i=0;i<K;i++)printf(" (%d,%d,%d)",st[i]/c/b,(st[i]/c)%b,st[i]%c);}
 puts("");}
