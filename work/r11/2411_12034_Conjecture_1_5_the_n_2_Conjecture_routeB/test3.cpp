// exact: for random posets & all y, count c[x][k] = #labelings with y last token, x token k, final position x.
// D: c[x][n-1]*(n-1) <= sum_k c[x][k].  K: c[x][n-1] <= c[x][k] for each k. S: sum_x c[x][n-1] <= (n-2)! strict if >=2 minimals below y
#include <bits/stdc++.h>
using namespace std; int n; int up[12]; mt19937 rng;
static inline void rem(int*at,int*pos,int v){while(1){int b=-1;for(int m=up[v];m;m&=m-1){int u=__builtin_ctz(m);if(at[u]&&(b<0||at[u]<at[b]))b=u;} if(b<0){at[v]=0;return;} at[v]=at[b];pos[at[v]]=v;v=b;}}
int main(int c,char**a){rng.seed(atoi(a[1]));long N=atol(a[2]);n=atoi(a[3]);int mm=c>4?atoi(a[4]):2;long D=0,K=0,S=0,tot=0;double best=0,bestr=0;
 while(N--){double p=0.1+0.05*(rng()%10);bool lt[12][12];memset(lt,0,sizeof lt);
  int nm=mm+rng()%2; for(int i=0;i<n;i++)for(int j=max(i+1,nm);j<n;j++)lt[i][j]=(rng()%1000)<1000*p;
  for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(lt[i][k]&&lt[k][j])lt[i][j]=1;
  int dn[12];for(int i=0;i<n;i++){up[i]=dn[i]=0;for(int j=0;j<n;j++){if(lt[i][j])up[i]|=1<<j;if(lt[j][i])dn[i]|=1<<j;}}
  for(int y=nm;y<n;y++){vector<int>ms;for(int i=0;i<n;i++)if(dn[y]>>i&1&&!dn[i])ms.push_back(i);if(ms.size()<2)continue;
   vector<vector<long>>cn(n,vector<long>(n,0));vector<int>s(n-1);iota(s.begin(),s.end(),1);long f=0;
   do{f++;int at[12],pos[13],o[12];int q=0;for(int i=0;i<n;i++)at[i]=o[i]=i==y?n:s[q++];for(int i=0;i<n;i++)pos[at[i]]=i;
     for(int t=1;t<n;t++)rem(at,pos,pos[t]); int z=pos[n]; cn[z][o[z]]++;}while(next_permutation(s.begin(),s.end()));
   tot++;long ss=0;auto show=[&](const char*w,int x){printf("%s n=%d y=%d x=%d up:",w,n,y,x);for(int i=0;i<n;i++)printf(" %d",up[i]);printf(" c:");for(int k=1;k<n;k++)printf(" %ld",cn[x][k]);puts("");};
   for(int x:ms){long su=0;bool bk=0;for(int k=1;k<n;k++){su+=cn[x][k];if(cn[x][k]<cn[x][n-1])bk=1;}ss+=cn[x][n-1];
     if(su)bestr=max(bestr,(double)cn[x][n-1]*(n-1)/su);
     if(bk&&K++<3)show("K",x); if(cn[x][n-1]*(n-1)>su&&D++<3)show("D",x);}
   double r=(double)ss*(n-1)/f;best=max(best,r);if(r>=1){S++;show("S",0);}
  }}
 printf("n=%d tested %ld D-fail %ld K-fail %ld S-fail %ld best sum %.4f best ratio %.4f\n",n,tot,D,K,S,best,bestr);}
