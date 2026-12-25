// vertices = up-runs (number of descents so far); edge run(s)-run(t) for one chosen witness s of each witnessed rise t.
// mode ex L : exhaustive all words length<=L ; mode rnd seed secs : long biased words
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define M 420
int u[M],A[M],rn[M]; char w[M];
static int bad[3]={0,0,0}; // near, far, and 'all' (some witness choice joins distinct comps greedily)
typedef unsigned char lab;
static void rep(int k,int n,const char*nm){ if(bad[k]++<3){w[n]=0;printf("CYCLE %s len %d %s\n",nm,n,w);fflush(stdout);} }
int L; long long cnt=0;
static int wit(int t,int*first){int r=u[t]-1,last=-1;*first=-1;for(int s=t-1;s>=0;s--)if(u[s]==r&&A[t]-A[s]-r*(t-s)==-1){if(last<0)last=s;*first=s;}return last;}
static void dfs(int t,const lab*c0,const lab*c1,int f0,int f1){
  cnt++; if(t==L)return;
  A[t+1]=A[t]+u[t];
  lab a[40],b[40];
  // down
  w[t]='-';u[t+1]=u[t]-1;rn[t+1]=rn[t]+1;memcpy(a,c0,40);memcpy(b,c1,40);a[rn[t]+1]=rn[t]+1;b[rn[t]+1]=rn[t]+1;dfs(t+1,a,b,f0,f1);
  w[t]='+';u[t+1]=u[t]+1;rn[t+1]=rn[t];int fs,ls=wit(t,&fs);
  if(ls<0){dfs(t+1,c0,c1,f0,f1);return;}
  memcpy(a,c0,40);memcpy(b,c1,40);int k=rn[t];
  if(f0){int x=a[rn[ls]],y=a[k];if(x==y){rep(0,t+1,"near");f0=0;}else for(int i=0;i<=k;i++)if(a[i]==y)a[i]=x;}
  if(f1){int x=b[rn[fs]],y=b[k];if(x==y){rep(1,t+1,"far");f1=0;}else for(int i=0;i<=k;i++)if(b[i]==y)b[i]=x;}
  if(f0||f1)dfs(t+1,a,b,f0,f1);
}
int P[2][M];int fnd(int*p,int x){while(p[x]!=x)x=p[x]=p[p[x]];return x;}
int main(int c,char**v){
 if(v[1][0]=='e'){L=atoi(v[2]);lab a[40]={0};u[0]=0;dfs(0,a,a,1,1);printf("exhaustive %d nodes %lld near %d far %d\n",L,cnt,bad[0],bad[1]);return 0;}
 srand48(atoi(v[2]));double T=atof(v[3]);time_t t0=time(0);long long n=0;int mg=-99;double mr=0;
 while(time(0)-t0<T){ int N=60+lrand48()%340; double p=drand48()*0.5,q=drand48()*0.5; if(lrand48()%2)p*=0.1; if(lrand48()%2)q*=0.1; double drift=drand48();
  int f[2]={1,1},W=0,D=0;u[0]=A[0]=rn[0]=0;P[0][0]=P[1][0]=0;
  int pre=lrand48()%40;
  for(int t=0;t<N;t++){A[t+1]=A[t]+u[t];int fs,ls=wit(t,&fs);int up=ls>=0; if(t<pre)up=drand48()<drift; else if(drand48()<(up?p:q))up=!up;
   w[t]=up?'+':'-';u[t+1]=u[t]+(up?1:-1);rn[t+1]=rn[t]+!up;
   if(!up){D++;int k=rn[t+1];P[0][k]=P[1][k]=k;}
   else if(ls>=0){W++;int s[2]={ls,fs};for(int g=0;g<2;g++)if(f[g]){int x=fnd(P[g],rn[s[g]]),y=fnd(P[g],rn[t]);if(x==y){f[g]=0;rep(g,t+1,g?"far":"near");}else P[g][x]=y;}}
   if(W-D>0){w[t+1]=0;printf("COUNTEREXAMPLE %s\n",w);return 0;}
   if(t>50){double r=(double)W/D;if(r>mr)mr=r;}
  }n++;}
 printf("random words %lld near %d far %d maxW/D %.3f\n",n,bad[0],bad[1],mr);
}
