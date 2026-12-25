// local search: find A subset Z_m, 0 in A, |A|=k, sigma in [1,R], with constraints:
// mode 0: none; mode 1: A subset [0, m-g] (gap >= g); mode 2: exactly e even elements (m even)
#include <stdio.h>
#include <stdlib.h>
int m,k,R,mode,par; int A[400]; int sig[400]; int in[400];
static unsigned long long s=88172645463325252ULL;
unsigned rnd(){s^=s<<13;s^=s>>7;s^=s<<17;return (unsigned)s;}
int cost(){int c=0;for(int n=0;n<m;n++){if(sig[n]==0)c+=3;else if(sig[n]>R)c+=sig[n]-R;}return c;}
void addel(int x,int d){ for(int i=0;i<k;i++){ if(A[i]<0)continue; sig[(A[i]+x)%m]+=2*d;} sig[(2*x)%m]+=d; }
int allowed(int x){ if(mode==1) return x<=m-par; return 1;}
int main(int argc,char**argv){m=atoi(argv[1]);k=atoi(argv[2]);R=atoi(argv[3]);mode=atoi(argv[4]);par=atoi(argv[5]);long iters=atol(argv[6]);int tries=atoi(argv[7]);s+=atoi(argv[8]);
 for(int t=0;t<tries;t++){
  for(int i=0;i<m;i++){sig[i]=0;in[i]=0;}
  // init
  int cnt=0; A[0]=0; in[0]=1;
  for(int i=0;i<k;i++)A[i]=-1;
  // build
  A[0]=0;in[0]=1; sig[0]=1; cnt=1;
  int ne=1; // evens count
  while(cnt<k){int x=rnd()%m; if(in[x]||!allowed(x))continue;
    if(mode==2){int ev=(x%2==0); if(ev && ne>=par)continue; if(!ev && (cnt-ne)>=k-par)continue; ne+=ev;}
    addel(x,1); A[cnt]=x; in[x]=1; cnt++;}
  int c=cost();
  for(long it=0;it<iters&&c>0;it++){
    int i=1+rnd()%(k-1); int x=rnd()%m; if(in[x]||!allowed(x))continue;
    if(mode==2 && (x%2)!=(A[i]%2))continue;
    int old=A[i]; A[i]=-1; addel(old,-1); in[old]=0;
    addel(x,1); A[i]=x; in[x]=1;
    int c2=cost();
    if(c2<=c || (rnd()%1000)<3) c=c2; else { A[i]=-1; addel(x,-1); in[x]=0; addel(old,1); A[i]=old; in[old]=1; }
  }
  if(c==0){printf("FOUND m=%d k=%d:",m,k);for(int i=0;i<k;i++)printf(" %d",A[i]);printf("\n");return 0;}
 }
 printf("none m=%d k=%d mode=%d par=%d\n",m,k,mode,par);return 1;}
