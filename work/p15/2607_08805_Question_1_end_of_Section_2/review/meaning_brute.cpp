// Literal check of the paper's definitions: for every A={0,p,q} in Z_n enumerate ALL subsets B,
// test (A-A)cap(B-B)={0} and (A-A)+B=Z_n, record min and max |B|. Unstable count = n*(#A containing 0)/3.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <numeric>
typedef unsigned u;
int main(int c,char**v){int lo=atoi(v[1]),hi=atoi(v[2]);
for(int n=lo;n<=hi;n++){u F=(1u<<n)-1;auto rot=[&](u x,int k){return k?((x<<k)|(x>>(n-k)))&F:x;};
 bool prime=true;for(int d=2;d*d<=n;d++)if(n%d==0)prime=false;
 int phi=0;for(int i=1;i<=n;i++)if(std::gcd(i,n)==1)phi++;
 // difference sets of all B
 std::vector<u> diff(1u<<n);
 for(u B=1;B<=F;B++){int b=__builtin_ctz(B);u r=B&(B-1);if(!r){diff[B]=1;continue;}
  u x=0,y=0;for(u t=r;t;t&=t-1){int e=__builtin_ctz(t)-b;x|=1u<<e;y|=1u<<(n-e);}diff[B]=diff[r]|x|y;}
 long uns=0;
 for(int p=1;p<n;p++)for(int q=p+1;q<n;q++){u D=diff[1u|1u<<p|1u<<q];int mn=99,mx=-1;
  for(u B=0;B<=F;B++){if((diff[B]&D)!=1)continue;u C=0;for(u t=B;t;t&=t-1)C|=rot(D,__builtin_ctz(t));
   if(C!=F)continue;int k=__builtin_popcount(B);if(k<mn)mn=k;if(k>mx)mx=k;}
  if(mn!=mx)uns++;}
 long U=n*uns/3,rhs6=(long)n*phi*(n-2);
 printf("n=%d %s unstable=%ld (check div %ld) bound=%ld/6=%.2f %s\n",n,prime?"prime":"composite",U,n*uns%3,rhs6,rhs6/6.0,6*U>=rhs6?"holds":"FAILS");fflush(stdout);}
}
