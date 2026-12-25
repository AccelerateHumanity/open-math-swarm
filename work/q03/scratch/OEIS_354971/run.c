#include <stdio.h>
#include <stdlib.h>
int main(int c,char**v){long N=atol(v[1]);unsigned*a=malloc(4*(N+2)),*k=calloc(N+2,4);
a[1]=1;a[2]=0;k[1]=1;k[0]=1;long r=1,cnt[10]={0};
for(long n=2;n<N;n++){a[n+1]=k[a[n-a[n]]];k[a[n+1]]++;
 if(a[n+1]==a[n])r++;else{cnt[r>9?9:r]++;if(r>=4&&(cnt[r]<=25||r>=5)){printf("run %ld end %ld val %u src:",r,n,a[n]);for(int j=-1;j<r+1;j++){long p=n-r+1+j;long q=p-1-(long)a[p-1];printf(" %u<-a[%ld]=%u",a[p],q,q>0?a[q]:0);}puts("");}r=1;}}
for(int i=1;i<10;i++)printf("%d:%ld ",i,cnt[i]);puts("");
for(int i=0;i<40;i++)printf("k[%d]=%u ",i,k[i]);puts("");
for(int i=1;i<120;i++)printf("%u ",a[i]);puts("");for(long i=N-60;i<N;i++)printf("%u ",a[i]);puts("");
unsigned m=0;long mi=0;for(long i=1;i<=N;i++)if(a[i]>m)m=a[i],mi=i;printf("max %u at %ld\n",m,mi);}
