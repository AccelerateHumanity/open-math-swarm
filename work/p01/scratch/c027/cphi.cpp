#include <bits/stdc++.h>
using namespace std; typedef uint32_t u;
int main(int argc,char**argv){ int N=atoi(argv[1]); int K=18; int E=2*N; // exponents in half units
 int Z=(int)sqrt(18.0*E)+3; int W=2*Z+1;
 vector<u> P((size_t)W*(E+1),0),Q; P[(size_t)Z*(E+1)+0]=1;
 vector<int> ns; for(int n=-200;n<=200;n++) if(n*n<=E) ns.push_back(n);
 for(int it=0;it<K;it++){ Q.assign(P.size(),0);
  for(int z=0;z<W;z++) for(int e=0;e<=E;e++){ u v=P[(size_t)z*(E+1)+e]; if(!v)continue;
    for(int n:ns){ int e2=e+n*n; if(e2>E)continue; int z2=z+n; if(z2<0||z2>=W)continue; Q[(size_t)z2*(E+1)+e2]+=v; } }
  P.swap(Q);}
 vector<u> th(N+1,0); for(int e=0;e<=E;e+=2) th[e/2]=P[(size_t)Z*(E+1)+e];
 // divide by (q;q)^18: multiply by 1/(q;q) 18 times
 vector<u> a=th; for(int it=0;it<K;it++){ for(int m=1;m<=N;m++){ // multiply by 1/(1-q^m)
   for(int i=m;i<=N;i++) a[i]+=a[i-m]; } }
 printf("c(0..10):"); for(int i=0;i<=10;i++) printf(" %u",a[i]); printf("\n");
 for(int r:{19,25}){ int bad=0,cnt=0, v32=0; for(int n=r;n<=N;n+=30){cnt++; if(a[n]%16) bad++; if(a[n]%32==0) v32++;} printf("r=%d cnt=%d bad16=%d div32=%d\n",r,cnt,bad,v32);}
 // other residues mod 30 and mod 16
 for(int r=0;r<30;r++){ int ok=1; for(int n=r;n<=N;n+=30) if(a[n]%16){ok=0;break;} if(ok) printf("all 0 mod16 at r=%d\n",r);}
}
