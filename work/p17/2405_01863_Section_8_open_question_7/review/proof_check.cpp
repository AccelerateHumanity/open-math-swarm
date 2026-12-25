// Independent checks for the PROOF review. usage: proof_check MODE args
//  thm9            : theorem for every 4-regular red graph on 9 vertices with N(0)={1,2,3,4}, and K_5
//  rnd N count seed: theorem for random regular colourings of K_N (edge-switch chain)
//  lem4 r m        : every colouring of the edges between path and cycle: a type holds or an alternating x-y Ham. path exists
//  lem2 a b        : every colouring between two cycles: domination or an alternating Ham. cycle exists
//  lem4r r m cnt seed : the same as lem4 on random, locally improved colourings
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int N; int adj[2][24]; // adj[c][v] bitmask, colour 1 red, 0 blue; unused pairs are in neither
void setc(int u,int v,int c){adj[c][u]|=1<<v;adj[c][v]|=1<<u;adj[!c][u]&=~(1<<v);adj[!c][v]&=~(1<<u);}
bool dfs(int v,int used,int c,int y){ // next edge colour c
  int full=(1<<N)-1; if(used==full) return v==y;
  int cand=adj[c][v]&~used; if((used|1<<y)!=full) cand&=~(1<<y);
  while(cand){int w=__builtin_ctz(cand);cand&=cand-1; if(dfs(w,used|1<<w,!c,y))return true;} return false;}
bool ham(int x,int y){return dfs(x,1<<x,0,y)||dfs(x,1<<x,1,y);}
bool dfsc(int v,int used,int c){int full=(1<<N)-1; if(used==full) return c==0&&(adj[0][v]&1);
  int cand=adj[c][v]&~used; while(cand){int w=__builtin_ctz(cand);cand&=cand-1; if(dfsc(w,used|1<<w,!c))return true;} return false;}
// cycle through 0 leaving 0 by red and returning by blue (orientation is free)
long cnt=0,bad=0;
bool allpairs(){for(int x=0;x<N;x++)for(int y=x+1;y<N;y++)if(!ham(x,y))return false;return true;}
void enumreg(int u,int v,vector<int>&d,int n){
  if(u==N-1){ if(d[u]==n){cnt++; if(!allpairs())bad++;} return;}
  if(v==N){ if(d[u]==n) enumreg(u+1,u+2,d,n); return;}
  if(d[u]+N-v<n) return;
  if(d[u]<n&&d[v]<n){setc(u,v,1);d[u]++;d[v]++;enumreg(u,v+1,d,n);d[u]--;d[v]--;}
  setc(u,v,0);enumreg(u,v+1,d,n);}
int main(int ac,char**av){ string M=av[1];
 if(M=="thm9"){ for(int n:{2,4}){N=2*n+1;cnt=bad=0;memset(adj,0,sizeof adj);vector<int>d(N,0);
    for(int v=1;v<N;v++){setc(0,v,v<=n);if(v<=n){d[0]++;d[v]++;}} enumreg(1,2,d,n);
    printf("K_%d: colourings %ld (N(0) fixed), failures %ld\n",N,cnt,bad);} }
 if(M=="rnd"){ N=atoi(av[2]);long c=atol(av[3]);mt19937 g(atoi(av[4]));int n=(N-1)/2;
    for(int u=0;u<N;u++)for(int v=u+1;v<N;v++){int k=v-u;k=min(k,N-k);setc(u,v,k<=n/2);}
    for(long t=0;t<c;t++){int sw=t%3==0?3:200; while(sw--){int a=g()%N,b=g()%N,e=g()%N,f=g()%N; set<int>s{a,b,e,f}; if(s.size()<4)continue;
        if((adj[1][a]>>b&1)&&(adj[1][e]>>f&1)&&!(adj[1][a]>>e&1)&&!(adj[1][b]>>f&1)){setc(a,b,0);setc(e,f,0);setc(a,e,1);setc(b,f,1);}}
      cnt++; if(!allpairs())bad++;} printf("K_%d: %ld random colourings, all pairs, failures %ld\n",N,cnt,bad);}
 if(M=="lem4"||M=="lem4r"){int r=atoi(av[2]),m=atoi(av[3]);int L=2*r+1,K=2*m;N=L+K;int B=L*K;
    long typed=0; bool R=M=="lem4r"; mt19937_64 g(R?atoi(av[5]):0); u64 T=R?atoll(av[4]):1ull<<B; int full=(1<<K)-1,ev=0;for(int i=0;i<K;i+=2)ev|=1<<i;int od=full^ev;
    memset(adj,0,sizeof adj); for(int i=0;i+1<L;i++)setc(i,i+1,i%2==0);for(int i=0;i<K;i++)setc(L+i,L+(i+1)%K,i%2==0);
    int a0[2][24];memcpy(a0,adj,sizeof adj);
    for(u64 t=0;t<T;t++){int row[24]; if(!R)for(int i=0;i<L;i++)row[i]=(t>>(i*K))&full; else for(int i=0;i<L;i++){u64 z=g(); int k=z%4; // structured rows
          int e=(z>>8)&full,f=(z>>28)&full,h=(z>>44)&full; row[i]=k==0?e:k==1?(e&f&h):k==2?(e|f|h):(((z>>3)&1?ev:od)^(e&f&h));}
      int x=row[0],y=row[L-1],p=row[1],q=row[L-2];
      if((x&od)==od||(x&ev)==ev||!(y&ev)||!(y&od)||p==0||q==full){typed++;continue;}
      cnt++; memcpy(adj,a0,sizeof adj); for(int i=0;i<L;i++){adj[1][i]|=row[i]<<L;adj[0][i]|=(full^row[i])<<L;for(int j=0;j<K;j++)adj[(row[i]>>j)&1][L+j]|=1<<i;}
      if(!ham(0,L-1))bad++;}
    printf("Lemma 4 %s r=%d m=%d: with a type %ld, without %ld, of these no path: %ld\n",R?"sampled":"all",r,m,typed,cnt,bad);}
 if(M=="lem2"){int a=atoi(av[2]),b=atoi(av[3]),A=2*a,Bn=2*b;N=A+Bn;int f=(1<<Bn)-1;
    memset(adj,0,sizeof adj);for(int i=0;i<A;i++)setc(i,(i+1)%A,i%2==0);for(int i=0;i<Bn;i++)setc(A+i,A+(i+1)%Bn,i%2==0);int a0[2][24];memcpy(a0,adj,sizeof adj);
    int ev=0;for(int i=0;i<Bn;i+=2)ev|=1<<i;long dom=0;
    for(u64 t=0;t<1ull<<(A*Bn);t++){int row[24];for(int i=0;i<A;i++)row[i]=(t>>(i*Bn))&f;
      bool d1=(row[0]==0||row[0]==f),d2=(row[0]==ev||row[0]==(f^ev));for(int i=1;i<A;i++){if(row[i]!=(i%2?f^row[0]:row[0]))d1=false;if(row[i]!=row[0])d2=false;}
      if(d1||d2){dom++;continue;} cnt++;memcpy(adj,a0,sizeof adj);
      for(int i=0;i<A;i++){adj[1][i]|=row[i]<<A;adj[0][i]|=(f^row[i])<<A;for(int j=0;j<Bn;j++)adj[(row[i]>>j)&1][A+j]|=1<<i;}
      if(!dfsc(0,1,1))bad++;}
    printf("Lemma 2 cycles %d,%d: dominated %ld, others %ld, of these not mergeable: %ld\n",A,Bn,dom,cnt,bad);}
}
