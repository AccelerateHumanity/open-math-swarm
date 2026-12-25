// local inequality test: sequence Y=y1..yk of I-vertices, broken gaps; O of size d
#include <bits/stdc++.h>
using namespace std;
int d,k;int TO[6];// out masks in O
int sg[6];// bit i: o->y_i   (else y_i->o)
int bk;// bit i: y_i -> y_{i+1} missing
int endO[6],endII,endIO[6];
int main(int c,char**v){d=atoi(v[1]);k=atoi(v[2]);int Ed=d*(d-1)/2;map<array<int,6>,int>seen;double worst=1e9;long nb=0,tot=0;int shown=0;
 for(int x=0;x<1<<Ed;x++){memset(TO,0,sizeof TO);int e=0;for(int i=0;i<d;i++)for(int j=i+1;j<d;j++,e++)if(x>>e&1)TO[i]|=1<<j;else TO[j]|=1<<i;
  bool canon=1;for(int i=0;i+1<d;i++)if(__builtin_popcount(TO[i])<__builtin_popcount(TO[i+1]))canon=0;if(!canon)continue;
  for(long s=0;s<1l<<(d*k);s++){for(int o=0;o<d;o++)sg[o]=s>>(o*k)&((1<<k)-1);
   for(bk=0;bk<1<<(k-1);bk++){if(__builtin_popcount(bk)>d-1)continue;
    memset(endO,0,sizeof endO);memset(endIO,0,sizeof endIO);endII=0;
    // only count O-ends at i==k: handle by separate recursion filter
    // endO counted at every i; recompute with filter
    static int eo[6];memset(eo,0,sizeof eo);
    function<void(int,int,int)> g=[&](int i,int used,int last){ if(last>=0&&i==k)eo[last]++;
      for(int o=0;o<d;o++)if(!(used>>o&1)&&(last>=0?(TO[last]>>o&1):!(sg[o]>>(i-1)&1)))g(i,used|1<<o,o);
      if(i<k){bool ok=last>=0?(sg[last]>>i&1):!(bk>>(i-1)&1);if(ok){if(i+1==k){if(last>=0)endIO[last]++;else endII++;}g(i+1,used,-1);}}};
    for(int o=0;o<d;o++)g(0,1<<o,o);
    // A chosen adversarially among eligible (enough out-nbrs in Y)
    int el=0;for(int o=0;o<d;o++)if(__builtin_popcount(sg[o])>=d-__builtin_popcount(TO[o]))el|=1<<o;
    double val=endII,val0=endII;for(int o=0;o<d;o++){double a=-eo[o],b=endIO[o]*0.5;if(el>>o&1){val+=min(a,b);}else val+=b;}
    tot++;if(val<0){nb++;if(shown++<6||val<worst){printf("viol %.1f x=%d sg=",val,x);for(int o=0;o<d;o++){printf(" ");for(int i=0;i<k;i++)printf("%c",sg[o]>>i&1?'+':'-');}printf(" bk=%d II=%d\n",bk,endII);}}worst=min(worst,val);
   }}}
 printf("d=%d k=%d tot=%ld viol=%ld worst=%.1f\n",d,k,tot,nb,worst);}
