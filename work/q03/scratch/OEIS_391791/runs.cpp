// lower bound DP: only remaining-sets with <=K maximal runs are allowed
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u;
int main(int ac,char**av){int n=atoi(av[1]),K=atoi(av[2]);int S=n*(n+1)/2;
 auto runs=[](u m){return __builtin_popcountll(m&~(m<<1));};
 vector<vector<u>> lay(n+1);
 function<void(int,u,int)> gen=[&](int pos,u m,int k){ if(pos==n){lay[__builtin_popcountll(m)].push_back(m);return;}
   gen(pos+1,m,k); int nk=k+((pos==0||!(m>>(pos-1)&1))?1:0); if(nk<=K)gen(pos+1,m|(1ull<<pos),nk);};
 gen(0,0,0); for(auto&l:lay)sort(l.begin(),l.end());
 auto sum=[&](u m){int s=0;while(m){s+=__builtin_ctzll(m)+1;m&=m-1;}return s;};
 vector<u> prev,cur;vector<size_t> po,co; prev.resize(S/2+1);for(int i=0;i<=S/2;i++)prev[i]=2*i+S%2;po={0};
 auto idx=[&](int r,u m){return lower_bound(lay[r].begin(),lay[r].end(),m)-lay[r].begin();};
 for(int r=1;r<n;r++){size_t tot=0;co.clear();for(u m:lay[r]){co.push_back(tot);tot+=(S-sum(m))/2+1;}cur.assign(tot,0);
  #pragma omp parallel for schedule(dynamic,1000)
  for(size_t q=0;q<lay[r].size();q++){u m=lay[r][q];int U=S-sum(m),p=U&1,L=U/2+1;u A[1300]={0},B[1300]={0};
   for(u t=m;t;t&=t-1){int c=__builtin_ctzll(t)+1;u m2=m^(1ull<<(c-1));if(runs(m2)>K)continue;const u*P=&prev[po[idx(r-1,m2)]];
    int pc=(p+c)&1; int s=(p+c-pc)/2; for(int i=0;i<L;i++)A[i]=max(A[i],P[i+s]);
    int i=0;for(;i<L&&2*i+p<c;i++){B[i]=max(B[i],P[(c-2*i-p-pc)/2]);}
    int sh=(c-p+pc)/2;for(;i<L;i++)B[i]=max(B[i],P[i-sh]);}
   u*O=&cur[co[q]];for(int i=0;i<L;i++)O[i]=A[i]+B[i];}
  swap(prev,cur);swap(po,co);}
 vector<u> w(n+1);u b=0;for(int c=1;c<=n;c++){w[c]=prev[po[idx(n-1,((1ull<<n)-1)^(1ull<<(c-1)))]+c/2];b=max(b,w[c]);}
 long long e=0; printf("n=%d K=%d a=%llu conj=%d opt:",n,K,(unsigned long long)((u)S*(1ull<<(n-1))+b)/2,(n+3)/2);for(int c=1;c<=n;c++)if(w[c]==b)printf(" %d",c),e=c;
 int j=(n+3)/2; printf(" | deficits/2^n around conj:");for(int c=max(1,j-3);c<=min(n,j+4);c++)printf(" %d:%llu(%.5f)",c,(unsigned long long)(b-w[c])/2,(b-w[c])/2/pow(2,n));puts("");}
