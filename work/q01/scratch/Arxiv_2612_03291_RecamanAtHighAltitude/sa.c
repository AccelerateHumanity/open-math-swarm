// anneal periodic words (length n, gain g>0 per period): minimise E-g, E=unwitnessed rises per period. E<g would refute W<=D (repeat the word).
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <time.h>
int n,g;signed char w[400];int u[401],A[401];int hd[1200],nx[400];
static int eval(void){ // period 0 offsets; time i+n*(-c): height u[i]-g*c
  int mn=0,mx=0;u[0]=A[0]=0;for(int i=0;i<n;i++){A[i+1]=A[i]+u[i];u[i+1]=u[i]+w[i];if(u[i]<mn)mn=u[i];if(u[i]>mx)mx=u[i];}
  for(int h=0;h<=mx-mn;h++)hd[h]=-1; for(int i=0;i<n;i++){nx[i]=hd[u[i]-mn];hd[u[i]-mn]=i;}
  int E=0;
  for(int t=0;t<n;t++)if(w[t]>0){int r=u[t]-1,ok=0;
    for(int c=0;!ok;c++){int h=r+g*c; if(h>mx)break; if(h<mn)continue; // s in period -c with offset height h
      // sum over [s-cn, t) of u : periods -c..-1 full sums from offset s
      long S=A[t]; for(int d=1;d<=c;d++)S+=A[n]-(long)g*d*n; // whole periods -1..-c
      for(int s=hd[h-mn];s>=0;s=nx[s]){ if(c==0&&s>=t)continue; long X=S-(A[s]-(long)g*c*s); long len=t+(long)c*n-s; if(X-r*len==-1){ok=1;break;}}
    } E+=!ok;}
  return E-g;}
int main(int a,char**v){srand48(atoi(v[1]));double T=atof(v[2]);time_t t0=time(0);int hist[50]={0};long ev=0;int tot=0;
 while(time(0)-t0<T){g=1+lrand48()%5;n=(g%2)+2*(10+lrand48()%60);if(n<2*g)continue;int U=(n+g)/2;
  for(int i=0;i<n;i++)w[i]=i<U?1:-1;for(int i=n-1;i>0;i--){int j=lrand48()%(i+1);signed char q=w[i];w[i]=w[j];w[j]=q;}
  int e=eval(),b=e;int IT=400000;for(int k=0;k<IT;k++){double te=1.2*pow(0.12,(double)k/IT);int i=lrand48()%n,j=(lrand48()%3)?(i+1+lrand48()%4)%n:lrand48()%n;if(w[i]==w[j])continue;
   int i2=-1,j2=-1; if(lrand48()%2){int q=lrand48()%n;for(int z=0;z<n;z++){int x=(q+z)%n,y=(x+1)%n;if(x!=i&&x!=j&&y!=i&&y!=j&&w[x]==w[j]&&w[y]==w[i]){i2=x;j2=y;break;}}} // compensating swap keeps area nearly fixed
   signed char q;
#define SW(x,y) {q=w[x];w[x]=w[y];w[y]=q;}
   SW(i,j) if(i2>=0)SW(i2,j2) int f=eval();ev++;
   if(f<=e||drand48()<exp((e-f)/te)){e=f;if(e<b)b=e;if(e<0){printf("COUNTEREXAMPLE g=%d n=%d E-g=%d ",g,n,e);for(int z=0;z<n;z++)putchar(w[z]>0?'+':'-');puts("");fflush(stdout);return 0;}}
   else{if(i2>=0)SW(i2,j2) SW(i,j)}}
  tot++;hist[b<49?b:49]++;}
 printf("runs %d evals %ld best(E-g) histogram:",tot,ev);for(int i=0;i<12;i++)printf(" %d:%d",i,hist[i]);puts("");}
