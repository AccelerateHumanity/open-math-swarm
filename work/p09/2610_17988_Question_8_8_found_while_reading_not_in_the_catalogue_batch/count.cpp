// count lattice points of kP and sigma-fixed ones, k=0..K. input: facets file (a.x<=b), bbox lo/hi, sigma as coordinate permutation
#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){int K=atoi(argv[2]);ifstream in(argv[1]);int nf;in>>nf;vector<array<long,6>>A(nf);vector<long>B(nf);
 for(int i=0;i<nf;i++){for(int j=0;j<6;j++)in>>A[i][j];in>>B[i];}
 array<long,6>lo,hi;int pm[6];for(auto&x:lo)in>>x;for(auto&x:hi)in>>x;for(int j=0;j<6;j++)in>>pm[j];
 for(int k=0;k<=K;k++){long tot=0,fix=0;long x[6];
  function<void(int)> rec=[&](int d){ if(d==6){for(int i=0;i<nf;i++){long s=0;for(int j=0;j<6;j++)s+=A[i][j]*x[j];if(s>B[i]*k)return;}
     tot++;bool f=true;for(int j=0;j<6;j++)if(x[pm[j]]!=x[j])f=false;if(f)fix++;return;}
   for(x[d]=lo[d]*k;x[d]<=hi[d]*k;x[d]++){ // prune: facets involving only coords<=d
     bool ok=true;for(int i=0;i<nf&&ok;i++){bool only=true;for(int j=d+1;j<6;j++)if(A[i][j])only=false;if(only){long s=0;for(int j=0;j<=d;j++)s+=A[i][j]*x[j];if(s>B[i]*k)ok=false;}}
     if(ok)rec(d+1);} };
  rec(0);printf("%d %ld %ld\n",k,tot,fix);fflush(stdout);}
}
