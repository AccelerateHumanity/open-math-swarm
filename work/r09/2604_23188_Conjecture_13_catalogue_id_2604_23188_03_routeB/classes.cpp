// Test per-letter refinements: for a class X of abelian squares, is #X(w) >= floor((A+2)/4) for all words?
#include <cstdio>
#include <set>
#include <string>
#include <vector>
#include <map>
#include <cstdlib>
using namespace std;
int main(int c,char**v){int N=atoi(v[1]);
 vector<string> nm={"first=a","last=a","first|last=a","maj a (tie no)","maj a (tie yes)","mid-left a","mid-right a","midany a","#t: sq with 2t a's","first&last=a","#t>0 lens a-contained","total-Fb","tie first"};
 for(int n=8;n<=N;n++){ vector<int> worst(nm.size(),99); vector<string> ex(nm.size());
  #pragma omp parallel for schedule(dynamic,256)
  for(int x=0;x<(1<<n);x++){ vector<int> P(n+1,0); string s(n,'b'); for(int i=0;i<n;i++){int a=(x>>i)&1; if(a)s[i]='a'; P[i+1]=P[i]+a;}
   int A=P[n],B=n-A; if(A<4||B<4)continue; set<string> S; for(int i=0;i<n;i++)for(int m=1;i+2*m<=n;m++) if(P[i+2*m]-2*P[i+m]+P[i]==0) S.insert(s.substr(i,2*m));
   vector<int> k(nm.size(),0); set<int> T;
   for(auto&u:S){int L=u.size(),m=L/2,ac=0; for(char z:u)ac+=z=='a'; int f=u[0]=='a',l=u[L-1]=='a';
    k[0]+=f;k[1]+=l;k[2]+=f|l;k[3]+=2*ac>L;k[4]+=2*ac>=L;k[5]+=u[m-1]=='a';k[6]+=u[m]=='a';k[7]+=u[m-1]=='a'||u[m]=='a'; if(ac)T.insert(ac);k[9]+=f&&l; k[12]+= 2*ac>L||(2*ac==L&&f);}
   k[8]=T.size(); k[10]=T.size(); k[11]=(int)S.size()-(B+2)/4;
   #pragma omp critical
   for(size_t j=0;j<nm.size();j++){int d=k[j]-(A+2)/4; if(d<worst[j]){worst[j]=d;ex[j]=s;}}
  }
  printf("n=%d\n",n); for(size_t j=0;j<nm.size();j++)printf("  %-24s %d %s\n",nm[j].c_str(),worst[j],ex[j].c_str()); fflush(stdout);}
}
