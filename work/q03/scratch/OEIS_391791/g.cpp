// W_r(set,d): sum over 2^r futures of |final diff|, optimal play. payout score=(2^(n-1)*S+W)/2
#include <bits/stdc++.h>
using namespace std; typedef uint32_t u; 
int main(int ac,char**av){int n=atoi(av[1]);int S=n*(n+1)/2;size_t N=1u<<n;
 vector<vector<u>> lay(n+1);for(size_t m=0;m<N;m++)lay[__builtin_popcount(m)].push_back(m);
 vector<uint64_t> off(N);vector<u> prev,cur;
 auto sum=[&](u m){int s=0;while(m){s+=__builtin_ctz(m)+1;m&=m-1;}return s;};
 // index i -> d = 2i + p, p=(S-sum)%2, 0<=d<=U=S-sum
 {prev.resize(S/2+1);for(int i=0;i<=S/2;i++)prev[i]=2*i+S%2;off[0]=0;}
 for(int r=1;r<n;r++){size_t tot=0;for(u m:lay[r]){off[m]=tot;tot+=(S-sum(m))/2+1;}cur.assign(tot,0);
  #pragma omp parallel for schedule(dynamic,1000)
  for(size_t q=0;q<lay[r].size();q++){u m=lay[r][q];int U=S-sum(m),p=U&1,L=U/2+1;u A[400]={0},B[400]={0};
   for(u t=m;t;t&=t-1){int c=__builtin_ctz(t)+1;const u*P=&prev[off[m^(1u<<(c-1))]];
    int pc=(p+c)&1; int s=(p+c-pc)/2; for(int i=0;i<L;i++)A[i]=max(A[i],P[i+s]);
    int i=0;for(;i<L&&2*i+p<c;i++){B[i]=max(B[i],P[(c-2*i-p-pc)/2]);}
    int sh=(c-p+pc)/2;for(;i<L;i++)B[i]=max(B[i],P[i-sh]);}
   u*O=&cur[off[m]];for(int i=0;i<L;i++)O[i]=A[i]+B[i];}
  swap(prev,cur);}
 vector<unsigned long long> sc(n+1);unsigned long long b=0;for(int c=1;c<=n;c++){u w=prev[off[(N-1)^(1u<<(c-1))]+c/2];sc[c]=((unsigned long long)S*(1ull<<(n-1))+w)/2;b=max(b,sc[c]);}
 printf("n=%d a=%llu conj=%d opt:",n,b,(n+3)/2);for(int c=1;c<=n;c++)if(sc[c]==b)printf(" %d",c);
 printf(" | deficits:");for(int c=1;c<=n;c++)printf(" %llu",b-sc[c]);puts("");}
