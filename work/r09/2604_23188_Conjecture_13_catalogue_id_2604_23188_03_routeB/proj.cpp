// N_a = #{t>=1: some abelian square with 2t a's}, N_b likewise. Test  sq >= N_a+N_b  and  N_a+N_b >= F.
#include <cstdio>
#include <set>
#include <string>
#include <vector>
#include <cstdlib>
using namespace std;
int main(int c,char**v){int N=atoi(v[1]);
 for(int n=4;n<=N;n++){ int w1=99,w2=99,w3=99,w4=99; long c1=0,c2=0; string e1,e2,e3,e4;
  #pragma omp parallel for schedule(dynamic,256)
  for(int x=0;x<(1<<(n-1));x++){ vector<int> P(n+1,0); string s(n,'b'); for(int i=0;i<n;i++){int a=(x>>i)&1; if(a)s[i]='a'; P[i+1]=P[i]+a;}
   int A=P[n],B=n-A; set<string> S; set<int> Ta,Tb; set<pair<int,int>> Cl; for(int i=0;i<n;i++)for(int m=1;i+2*m<=n;m++) if(P[i+2*m]-2*P[i+m]+P[i]==0) {S.insert(s.substr(i,2*m)); int a=P[i+m]-P[i],b=m-a; if(a)Ta.insert(a); if(b)Tb.insert(b); Cl.insert({a,b});}
   int q=S.size(),Q=Ta.size()+Tb.size(),d1=q-Q; bool ok=A>=4&&B>=4; int F=(A+2)/4+(B+2)/4;
   #pragma omp critical
   { if(d1<0)c1++; if(d1<w1){w1=d1;e1=s;} if(ok){ if(Q<F)c2++; if(Q-F<w2){w2=Q-F;e2=s;} int cc=(int)Cl.size()-F; if(cc<w3){w3=cc;e3=s;} } }
  }
  printf("n=%d sq-(Na+Nb) min %d (%ld bad) %s | Na+Nb-F min %d (%ld bad) %s | classes-F %d %s\n",n,w1,c1,e1.c_str(),w2,c2,e2.c_str(),w3,e3.c_str()); fflush(stdout);}
}
