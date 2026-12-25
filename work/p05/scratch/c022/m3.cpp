// annealing for 4-uniform families on [n], no 4-set shattered
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){int n=atoi(v[1]);double secs=atof(v[2]);vector<int>S;for(int m=0;m<1<<n;m++)if(__builtin_popcount(m)==4)S.push_back(m);int K=S.size();
 vector<vector<int>>tr(K,vector<int>(K));for(int i=0;i<K;i++)for(int j=0;j<K;j++){int t=0,k=0;for(int b=0;b<n;b++)if(S[i]>>b&1){if(S[j]>>b&1)t|=1<<k;k++;}tr[i][j]=t;}
 mt19937 R(atoi(v[3]));uniform_real_distribution<double>U(0,1);int target=(n-1)*(n-2)*(n-3)/6+n-3,gb=0;auto t0=clock();
 while((clock()-t0)/1e6<secs){vector<vector<int>>ct(K,vector<int>(16,0));vector<int>dis(K,0),in(K,0);int sz=0,bad=0,best=0;long IT=n<=8?4000000:n==9?3000000:2000000;double T0=.6;
  // energy = 1.0*#shattered members*lam - size
  double lam=1.3;for(long it=0;it<IT;it++){double T=T0*pow(.12,(double)it/IT);int j=R()%K;int d=in[j]?-1:1;int nb=0;
   for(int i=0;i<K;i++){int t=tr[i][j];bool ch=(d>0&&ct[i][t]==0)||(d<0&&ct[i][t]==1);nb+=(dis[i]+(ch?d:0)==16);}
   double de=lam*(nb-bad)-d;if(de<=0||U(R)<exp(-de/T)){for(int i=0;i<K;i++){int t=tr[i][j];if(d>0){if(ct[i][t]++==0)dis[i]++;}else if(--ct[i][t]==0)dis[i]--;}in[j]^=1;sz+=d;bad=nb;if(!bad&&sz>best)best=sz;}
   if((it&1023)==0&&(clock()-t0)/1e6>secs)break;}
  if(best>gb){gb=best;}printf("n=%d target=%d run=%d best=%d\n",n,target,best,gb);fflush(stdout);}
}
