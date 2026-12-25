/* reads graph6 (n<=62); keeps graphs edge-maximal for their max degree (non-full vertices form a clique);
   finds acyclic edge colouring with Delta+2 colours by DSATUR backtracking with random restarts; independently verifies. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long U;
int n,m,K,eu[2000],ev[2000],col[2000],at[64][64];U used[64];char adj[64][64];
static unsigned long long s=88172645463325252ULL;static unsigned rnd(){s^=s<<13;s^=s>>7;s^=s<<17;return s>>11;}
int okc(int u,int v,int c){U cm=used[u]&used[v];while(cm){int d=__builtin_ctzll(cm);cm&=cm-1;int x=u,t=d;
  while(at[x][t]>=0){x=at[x][t];t=(t==d)?c:d;} if(x==v&&t==c)return 0;}return 1;}
long nodes,lim;
U avail(int e){int u=eu[e],v=ev[e];U a=((1ULL<<K)-1)&~(used[u]|used[v]),r=0;while(a){int c=__builtin_ctzll(a);a&=a-1;if(okc(u,v,c))r|=1ULL<<c;}return r;}
int rec(int left){if(!left)return 1;if(++nodes>lim)return -1;int b=-1,bc=99,t=0;U ba=0;
 for(int e=0;e<m;e++)if(col[e]<0){U a=avail(e);int c=__builtin_popcountll(a);if(!c)return 0;if(c<bc||(c==bc&&rnd()%++t==0)){if(c<bc)t=1;bc=c;b=e;ba=a;}}
 int u=eu[b],v=ev[b];U all=0;for(int i=0;i<n;i++)all|=used[i];int freshdone=0;
 while(ba){int k=rnd()%__builtin_popcountll(ba);U q=ba;while(k--)q&=q-1;int c=__builtin_ctzll(q);ba&=~(1ULL<<c);
  if(!(all>>c&1)){if(freshdone)continue;freshdone=1;}
  col[b]=c;at[u][c]=v;at[v][c]=u;used[u]|=1ULL<<c;used[v]|=1ULL<<c;int r=rec(left-1);if(r)return r;
  col[b]=-1;at[u][c]=at[v][c]=-1;used[u]&=~(1ULL<<c);used[v]&=~(1ULL<<c);}
 return 0;}
int p[64];int fnd(int x){while(p[x]!=x)x=p[x];return x;}
int verify(){for(int e=0;e<m;e++)if(col[e]<0||col[e]>=K)return 0;
 for(int e=0;e<m;e++)for(int f=0;f<e;f++)if(col[e]==col[f]&&(eu[e]==eu[f]||eu[e]==ev[f]||ev[e]==eu[f]||ev[e]==ev[f]))return 0;
 for(int a=0;a<K;a++)for(int b=0;b<a;b++){for(int i=0;i<n;i++)p[i]=i;for(int e=0;e<m;e++)if(col[e]==a||col[e]==b){int x=fnd(eu[e]),y=fnd(ev[e]);if(x==y)return 0;p[x]=y;}}return 1;}
int main(int ac,char**av){int compl=ac>1&&!strcmp(av[1],"-c");char L[1000];long tot=0,kept=0,hard=0,fail=0,unk=0;long mx=0;
 while(fgets(L,1000,stdin)){tot++;n=L[0]-63;int k=0;memset(adj,0,sizeof adj);
  for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++){int b=(L[1+k/6]-63)>>(5-k%6)&1;if(compl)b=!b;adj[i][j]=adj[j][i]=b;}
  int dg[64],D=0;for(int i=0;i<n;i++){dg[i]=0;for(int j=0;j<n;j++)dg[i]+=adj[i][j];if(dg[i]>D)D=dg[i];}
  int mxl=1;for(int i=0;i<n&&mxl;i++)if(dg[i]<D)for(int j=0;j<i;j++)if(dg[j]<D&&!adj[i][j]){mxl=0;break;}
  if(!mxl)continue;kept++;K=D+2;m=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(adj[i][j]){eu[m]=i;ev[m++]=j;}
  int r=-1;long l=2000;for(int t=0;t<60&&r<0;t++){memset(col,-1,sizeof col);memset(at,-1,sizeof at);memset(used,0,sizeof used);nodes=0;lim=l;r=rec(m);if(t%4==3)l*=2;}
  if(r==1){if(!verify()){printf("BUG %s",L);return 1;}if(l>2000)hard++;}
  else if(r==0){fail++;printf("COUNTEREXAMPLE %s",L);}else{unk++;printf("UNKNOWN %s",L);}fflush(stdout);}
 printf("read %ld maximal %ld needed>4 restarts %ld fail %ld unknown %ld\n",tot,kept,hard,fail,unk);}
