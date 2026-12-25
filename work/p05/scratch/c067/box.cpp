// Conj 7.4 of 2609.13764: for each pi in S_m find rho with J_rho(pi) avoiding Box(2143). Backtracking left to right.
// args: m mode(0=exhaustive,1=random) count seed
#include <bits/stdc++.h>
using namespace std; int m,N; int s[64]; long long nodes; 
// new occurrence ending at position k (as '3', last, value s[k]=d with b<a<d<c)
bool bad(int k){ int d=s[k];
 // choose i1 leftwards; for boxed: rectangle columns i1..k, rows b..c only contains the 4 points
 for(int i=k-3;i>=0;i--){ int a=s[i]; if(a>=d) continue;
  // between i and k: need no point with value in (a,d); b=largest below a, c=smallest above d in between, b before c
  int b=-1,c=1000,pb=0,pc=0; bool ok=true;
  for(int j=i+1;j<k;j++){int v=s[j]; if(v>a&&v<d){ok=false;break;} if(v<a){if(v>b){b=v;pb=j;}} else if(v<c){c=v;pc=j;}}
  if(ok&&b>=0&&c<1000&&pb<pc) return true; }
 return false;}
int pi_[32]; bool used[64]; mt19937 rg;
bool rec(int k){ if(k==N) return true; nodes++; if(nodes>200000000LL) return false;
 if(k%2==0){ s[k]=2*pi_[k/2]-1; return !bad(k)&&rec(k+1);}
 int ord[32]; for(int i=0;i<m-1;i++)ord[i]=2*(i+1); 
 int p=s[k-1]; sort(ord,ord+m-1,[&](int x,int y){return abs(x-p)<abs(y-p);});
 for(int i=0;i<m-1;i++) if(!used[ord[i]]){used[ord[i]]=1; s[k]=ord[i]; bool r=!bad(k)&&rec(k+1); used[ord[i]]=0; if(r) return true;}
 return false;}
int main(int c,char**v){ m=atoi(v[1]); N=2*m-1; int mode=atoi(v[2]); long cnt=c>3?atol(v[3]):0; rg.seed(c>4?atoi(v[4]):1);
 iota(pi_,pi_+m,1); long long mxn=0,tot=0,fails=0;
 auto go=[&](){nodes=0; memset(used,0,sizeof used); bool r=rec(0); tot++; if(nodes>mxn){mxn=nodes; printf("hard %lld:",nodes);for(int i=0;i<m;i++)printf(" %d",pi_[i]);puts("");fflush(stdout);} if(!r){fails++;printf("%s:",nodes>200000000LL?"TIMEOUT":"FAIL");for(int i=0;i<m;i++)printf(" %d",pi_[i]);puts("");fflush(stdout); if(fails>5) exit(0);} };
 if(!mode){do go(); while(next_permutation(pi_,pi_+m));} else for(long t=0;t<cnt;t++){shuffle(pi_,pi_+m,rg);go();}
 printf("m=%d tot=%lld fails=%lld maxnodes=%lld\n",m,tot,fails,mxn);}
