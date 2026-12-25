#include "k6.h"
int main(){char b[99],o[40];u16 a[16];long c=0,t=0;while(fgets(b,99,stdin)){int n=readg6(b,a);t++;if(biFree(a,n)){c++;if(getenv("OUT"))fputs(b,stdout);}}fprintf(stderr,"%ld of %ld\n",c,t);}
