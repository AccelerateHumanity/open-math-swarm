#include <stdio.h>
#include <string.h>
typedef unsigned U; int n; U a[16];
static int conn(U s){ if(!s)return 0; U r=s&-s,f=r; while(f){U nw=0; while(f){int i=__builtin_ctz(f);f&=f-1;nw|=a[i];} f=nw&s&~r; r|=f;} return r==s;}
static int bip(U s){U A=0,B=0; U left=s; while(left){U f=left&-left; A|=f; left&=~f; int side=0; while(f){U nw=0,t=f; while(t){int i=__builtin_ctz(t);t&=t-1; if(a[i]&(side?B:A))return 0; nw|=a[i];} nw&=left; side^=1; if(side)B|=nw; else A|=nw; left&=~nw; f=nw;}} return 1;}
int main(int c,char**v){char l[64]; int want=c>1; long cnt=0;
 while(fgets(l,64,stdin)){ n=l[0]-63; memset(a,0,sizeof a); int k=0; for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++) if(((l[1+k/6]-63)>>(5-k%6))&1){a[i]|=1u<<j;a[j]|=1u<<i;}
  U full=(1u<<n)-1; 
  /* gamma */ int g=99,b=0;
  static char dom[1<<14];
  for(U s=1;s<=full;s++){int p=__builtin_popcount(s); if(p<g){U d=s;U t=s;while(t){int i=__builtin_ctz(t);t&=t-1;d|=a[i];} if(d==full&&conn(s))g=p;} if(p>b&&bip(s))b=p;}
  int rad=99,diam=0,uniq=0; for(int i=0;i<n;i++){U r=1u<<i,f=r;int e=0,last=0;while(r!=full){U nw=0;while(f){int j=__builtin_ctz(f);f&=f-1;nw|=a[j];}f=nw&~r;r|=f;e++;last=__builtin_popcount(f);} if(e<rad)rad=e; if(e>diam)diam=e; if(e==3&&last==1)uniq=1;}
  if(g>b-1)printf("LEMMA FAIL %s",l);
  if(g==b-1){cnt++; l[strcspn(l,"\n")]=0; printf("%s n=%d b=%d g=%d rad=%d diam=%d u=%d\n",l,n,b,g,rad,diam,uniq);} }
 fprintf(stderr,"tight %ld\n",cnt);}
