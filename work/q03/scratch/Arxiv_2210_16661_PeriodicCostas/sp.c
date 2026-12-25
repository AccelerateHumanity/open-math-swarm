#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n; int f[64]; int used[64]; long long cnt=0; long long welch=0;
/* d[h][i] = f(i+h mod n)-f(i), offset by n; set flag */
int d[64][64]; int has[64][64];
int cdist(int a,int b){int x=abs(a-b); return x<n-x?x:n-x;}
int okset(int h,int i,int v){ /* check d_h(i)=v against other known d_h(i') */
  for(int j=0;j<n;j++) if(j!=i && has[h][j] && d[h][j]==v && cdist(i,j)<=n-h-1) return 0;
  return 1;}
int ispow(){ /* check Welch: n+1 prime, f(i)+1 = a*alpha^i mod p, alpha primitive */
  int p=n+1; for(int q=2;q*q<=p;q++) if(p%q==0) return 0;
  /* alpha = (f1+1)/(f0+1) */
  int a0=f[0]+1, a1=f[1]+1; int inv=1; for(int e=0;e<p-2;e++) inv=inv*a0%p;
  int al=a1*inv%p; int x=a0;
  for(int i=0;i<n;i++){ if(x!=f[i]+1) return 0; x=x*al%p;}
  /* order of al = n */
  int y=al,o=1; while(y!=1){y=y*al%p;o++;} return o==n;}
void rec(int k){
  if(k==n){cnt++; if(n==1||ispow()) welch++; else {printf("NONWELCH n=%d:",n); for(int i=0;i<n;i++)printf(" %d",f[i]); printf("\n");} return;}
  for(int v=0;v<n;v++){ if(used[v]) continue;
    int ok=1; int j;
    f[k]=v;
    int setc=0; int sh[128],si[128];
    for(j=0;j<k && ok;j++){
      int h=k-j; int val=v-f[j];
      if(!okset(h,j,val)){ok=0;break;}
      d[h][j]=val; has[h][j]=1; sh[setc]=h; si[setc]=j; setc++;
      int h2=n-h; int val2=f[j]-v;
      if(!okset(h2,k,val2)){ok=0;break;}
      d[h2][k]=val2; has[h2][k]=1; sh[setc]=h2; si[setc]=k; setc++;
    }
    if(ok){used[v]=1; rec(k+1); used[v]=0;}
    for(int t=0;t<setc;t++) has[sh[t]][si[t]]=0;
  }
}
int main(int argc,char**argv){ n=atoi(argv[1]); rec(0); printf("n=%d singly periodic=%lld welch=%lld\n",n,cnt,welch); return 0;}
