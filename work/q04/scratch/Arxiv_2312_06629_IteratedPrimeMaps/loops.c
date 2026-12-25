// Enumerate loops of phi_k (x -> x+k if x prime, else largest prime factor)
// starting from every prime p <= B(k). Usage: loops K1 K2 N mode
// mode 0: B = k*k/2+1 (bound proved in Das, Thm 2.7); mode 1: B = cap given by argv[5]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  long K1=atol(argv[1]),K2=atol(argv[2]),N=atol(argv[3]);int mode=atoi(argv[4]);
  long cap = argc>5?atol(argv[5]):0;
  uint32_t *lpf=calloc(N+1,4); int32_t *st=calloc(N+1,4); int32_t *pos=calloc(N+1,4);
  for(long p=2;p<=N;p++) if(lpf[p]==0) for(long m=p;m<=N;m+=p) lpf[m]=p;
  long *path=malloc(sizeof(long)*10000000);
  for(long k=K1;k<=K2;k++){
    long B = mode==0 ? k*k/2+3 : (mode==2 ? (long)(2.0*k*__builtin_sqrt((double)k))+3 : cap); if(B>N) B=N;
    int32_t IP=(int32_t)(2*k), DN=(int32_t)(2*k+1);
    int nl=0; int overflow=0;
    printf("k %ld",k);
    for(long p=2;p<=B;p++){ if(lpf[p]!=p || st[p]==IP || st[p]==DN) continue;
      long t=0,np=0,q=p;
      while(1){
        if(st[q]==DN) break;
        if(st[q]==IP){ long L=t-pos[q]; // cycle found; find min element
          long mn=q; long r=q; long tt=0; // walk cycle
          do{ long x=r+k; if(x>N){overflow=1;break;} if(lpf[x]==x){r=x;} else {r=lpf[x];} if(r<mn) mn=r; tt++; }while(r!=q && tt<100000);
          printf(" %ld:%ld",L,mn); nl++; break; }
        st[q]=IP; pos[q]=(int32_t)t; path[np++]=q;
        long x=q+k; if(x>N){overflow=1;break;}
        if(lpf[x]==x){ q=x; t+=1; } else { q=lpf[x]; t+=2; }
      }
      for(long i=0;i<np;i++) st[path[i]]=DN;
    }
    printf(" | n=%d%s\n",nl,overflow?" OVERFLOW":"");
  }
  return 0;
}
