#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){long N=atol(argv[1]);char*r=calloc(N+1,1);
for(long m=2;m*m<=N;m++){long q=m*m;for(long a=q;a<=N;a+=q)for(long b=0;b<m&&a+b<=N;b++)r[a+b]=1;}
long c=0,last=0;for(long n=1;n<=N;n++)if(!r[n]){c++;last=n;if(n>1000)printf("%ld\n",n);}
printf("count %ld last %ld\n",c,last);}
