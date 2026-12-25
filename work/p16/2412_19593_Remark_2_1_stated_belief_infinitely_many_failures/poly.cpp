// P_m(q)=sum_{w in S_m} q^{L(w)}, L = #{i<j, j-i odd, w(i)>w(j)}, for every m<=M, exactly (two primes + CRT).
// Place values 1,2,...: putting the smallest remaining value at position p creates one odd inversion for each
// unfilled position before p of the other parity.  Only the parity word of the unfilled positions matters, up to
// complement: it is stored as the bit mask of adjacent pairs that DIFFER.  Words of length r occurring for m<=M
// have at most M-r equal adjacent pairs.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned __int128 u128;
const u64 PR[2]={2305843009213693951ULL,2305843009213693921ULL};
int main(int c,char**v){int M=atoi(v[1]); vector<vector<u64>> res[2];
 for(int z=0;z<2;z++){u64 P=PR[z]; res[z].resize(M+1);
  vector<u64> keys={0}; vector<u64> val={1}; int deg=0; res[z][1]={1};
  for(int r=2;r<=M;r++){ vector<u64> nk; int nb=r-1; u64 full=(1ULL<<nb)-1;
    for(int e=0;e<=min(M-r,nb);e++){ if(e==0){nk.push_back(full);continue;}
      u64 x=(1ULL<<e)-1; while(x<=full){nk.push_back(full^x); u64 a=x&-x,b=x+a; x=(((x^b)>>2)/a)|b;} }
    sort(nk.begin(),nk.end()); int nd=(r/2)*((r+1)/2); vector<u64> nv(nk.size()*(size_t)(nd+1),0);
    #pragma omp parallel for schedule(dynamic,256)
    for(size_t s=0;s<nk.size();s++){u64 k=nk[s]; u64*o=&nv[s*(nd+1)]; int par[64]; par[0]=0; for(int i=1;i<r;i++)par[i]=par[i-1]^((k>>(i-1))&1);
      int cnt[2]={0,0};
      for(int p=0;p<r;p++){int sh=cnt[par[p]^1]; cnt[par[p]]++; u64 q;
        if(p==0)q=k>>1; else if(p==r-1)q=k&((1ULL<<(nb-1))-1);
        else{u64 lo=k&((1ULL<<(p-1))-1); u64 bit=((k>>(p-1))^(k>>p))&1; q=lo|(bit<<(p-1))|((k>>(p+1))<<p);}
        size_t t=lower_bound(keys.begin(),keys.end(),q)-keys.begin(); if(t>=keys.size()||keys[t]!=q){fprintf(stderr,"missing\n");exit(1);}
        const u64*a=&val[t*(deg+1)]; for(int i=0;i<=deg;i++) if(a[i]){ if(i+sh>nd){fprintf(stderr,"deg\n");exit(1);} u64 y=o[i+sh]+a[i]; o[i+sh]=y>=P?y-P:y;} } }
    keys.swap(nk); val.swap(nv); deg=nd; size_t t=lower_bound(keys.begin(),keys.end(),full)-keys.begin();
    res[z][r].assign(val.begin()+t*(deg+1),val.begin()+(t+1)*(deg+1)); } }
 for(int m=1;m<=M;m++){printf("%d",m); for(size_t i=0;i<res[0][m].size();i++)printf(" %llu,%llu",res[0][m][i],res[1][m][i]); puts("");}}
