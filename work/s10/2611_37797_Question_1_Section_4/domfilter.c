/* Read graph6 graphs (n<=16) from stdin, compute domination polynomial,
   keep those for which D mod p splits into factors of degree <=2 for
   several primes p (necessary for an elementary abelian 2-group splitting field).
   Output: graph6 <tab> coefficients d_0 ... d_n */
#include <stdio.h>
#include <string.h>
#include <stdint.h>
typedef long long ll;
static int n; static unsigned nb[32];
static int parse(const char*s){ n=s[0]-63; memset(nb,0,sizeof nb); int k=0,bit=5; const char*p=s+1;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int v=((*p-63)>>bit)&1; if(v){nb[i]|=1u<<j;nb[j]|=1u<<i;} if(--bit<0){bit=5;p++;} } 
  for(int i=0;i<n;i++)nb[i]|=1u<<i; return n;}
static ll P; static int df;
static void pmulmod(ll*a,ll*b,ll*f,ll*r){ /* r=a*b mod f, f monic deg df */
  ll t[64]; memset(t,0,sizeof t); for(int i=0;i<df;i++)if(a[i])for(int j=0;j<df;j++)t[i+j]=(t[i+j]+a[i]*b[j])%P;
  for(int k=2*df-2;k>=df;k--){ ll c=t[k]; if(!c)continue; for(int i=0;i<=df;i++) t[k-df+i]=((t[k-df+i]-c*f[i])%P+P)%P; }
  for(int i=0;i<df;i++)r[i]=t[i]; }
static int test(ll*coef,int deg,ll p){ /* f = monic coef (deg), strip x factors already */
  P=p; ll f[40]; df=deg; for(int i=0;i<=deg;i++)f[i]=((coef[i]%p)+p)%p; if(df<=2)return 1;
  /* compute x^(p^2) mod f by repeated squaring */
  ll r[40],b[40],t[40]; memset(r,0,sizeof r); r[0]=1; memset(b,0,sizeof b); b[1]=1;
  ll e=p*p; while(e){ if(e&1){pmulmod(r,b,f,t);memcpy(r,t,sizeof t);} pmulmod(b,b,f,t);memcpy(b,t,sizeof t); e>>=1;}
  r[1]=(r[1]-1+P)%P; /* g = x^{p^2}-x mod f */
  ll g[40]; memcpy(g,r,sizeof g); ll acc[40]; memcpy(acc,g,sizeof acc);
  for(int k=1;k<df;k++){pmulmod(acc,g,f,t);memcpy(acc,t,sizeof t);}
  for(int i=0;i<df;i++)if(acc[i])return 0; return 1; }
int main(){ char line[256]; static int cnt[1<<16]; static unsigned dom[1<<16];
  ll primes[]={1009,1013,1019,1021,1031,1033,1039,1049,1051,1061};
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\n")]=0; parse(line);
    unsigned full=(1u<<n)-1; ll c[40]; memset(c,0,sizeof c); dom[0]=0;
    for(unsigned S=1;S<=full;S++){ unsigned low=S&-S; int v=__builtin_ctz(low); dom[S]=dom[S^low]|nb[v]; if(dom[S]==full)c[__builtin_popcount(S)]++; }
    int lo=0; while(c[lo]==0)lo++; ll q[40]; int deg=n-lo; for(int i=0;i<=deg;i++)q[i]=c[i+lo];
    int ok=1; for(int k=0;k<10&&ok;k++)ok=test(q,deg,primes[k]);
    if(ok){ printf("%s",line); for(int i=0;i<=n;i++)printf(" %lld",c[i]); printf("\n"); } }
  return 0; }
