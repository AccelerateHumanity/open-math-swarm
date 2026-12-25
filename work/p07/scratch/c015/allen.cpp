#include <bits/stdc++.h>
using namespace std;
int n,K; int col[16][16];
int f[1<<14][14][5];
int minchg(){
  int F=1<<n; const int INF=99;
  for(int m=0;m<F;m++)for(int v=0;v<n;v++)for(int c=0;c<K;c++)f[m][v][c]=INF;
  for(int u=0;u<n;u++)for(int v=0;v<n;v++)if(u!=v){f[(1<<u)|(1<<v)][v][col[u][v]]=0;}
  int best=INF;
  for(int m=0;m<F;m++)for(int v=0;v<n;v++)if(m>>v&1)for(int c=0;c<K;c++){int x=f[m][v][c]; if(x>=INF)continue;
    if(m==F-1){best=min(best,x);continue;}
    for(int w=0;w<n;w++)if(!(m>>w&1)){int c2=col[v][w];int y=x+(c2!=c); int &z=f[m|1<<w][w][c2]; if(y<z)z=y;}}
  return best;
}
int main(int argc,char**argv){n=atoi(argv[1]);K=atoi(argv[2]);int iters=atoi(argv[3]);mt19937 rng(atoi(argv[4]));
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){col[i][j]=col[j][i]=rng()%K;}
  int cur=minchg(),best=cur;
  for(int it=0;it<iters;it++){int i=rng()%n,j=rng()%n;if(i==j)continue;int old=col[i][j];int nc=rng()%K;if(nc==old)continue;
    col[i][j]=col[j][i]=nc;int v=minchg();
    if(v>=cur || rng()%20==0){cur=v;}else{col[i][j]=col[j][i]=old;}
    if(cur>best){best=cur;}
    if(cur>=K){printf("CE n=%d K=%d changes=%d\n",n,K,cur);for(int a=0;a<n;a++){for(int b=0;b<n;b++)printf("%d",a==b?9:col[a][b]);puts("");}return 0;}
  }
  printf("n=%d K=%d best=%d\n",n,K,best);}
