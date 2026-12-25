// Exhaustive check of claim (*): for A,B subsets of [0,N] with 0 in A and 0 in B, |B|<=|A|,
// there are b,b',b'' in B with |A+{b,b'}| + |A+{b,b',b''}| >= 2(|A|+|B|-1).
// Also records the minimum slack.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u;
int main(int argc,char**argv){int N=atoi(argv[1]); long long cnt=0,bad=0; int minslack=1e9;
 for(u A=1;A<(1ull<<(N+1));A+=2){int m=__builtin_popcountll(A);
  for(u B=1;B<(1ull<<(N+1));B+=2){int n=__builtin_popcountll(B); if(n>m) continue; cnt++;
   int bs[64],k=0; for(int i=0;i<=N;i++) if(B>>i&1) bs[k++]=i;
   int target=2*(m+n-1), best=-1e9;
   if(k==1){best=2*m;} else
   for(int i=0;i<k&&best<target;i++)for(int j=i+1;j<k&&best<target;j++){u U=(A<<bs[i])|(A<<bs[j]); int p=__builtin_popcountll(U); int mx=0;
     for(int l=0;l<k;l++){int q=__builtin_popcountll((A<<bs[l])&~U); if(q>mx)mx=q;}
     best=max(best,2*p+mx);}
   if(best<target){bad++; if(1){fprintf(stderr,"BAD A=%llx B=%llx\n",A,B);}}
  }}
 printf("N=%d pairs=%lld bad=%lld\n",N,cnt,bad);}
