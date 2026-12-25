// all signatures of diamond rings R_k, k=2,3,4, one rotation system; states (dart,sign) as in the Lean file
#include <cstdio>
#include <vector>
using namespace std;
int main(){for(int k=2;k<=4;k++){int m=6*k,n=4*k;vector<vector<int>>inc(n);int e=0;
 auto add=[&](int a,int b){inc[a].push_back(2*e);inc[b].push_back(2*e+1);e++;};
 for(int i=0;i<k;i++){int o=4*i;add(o,o+1);add(o,o+2);add(o+1,o+2);add(o+1,o+3);add(o+2,o+3);add(o+3,(o+4)%n);}
 vector<int>nx(2*m),pv(2*m);for(auto&h:inc)for(int i=0;i<3;i++){nx[h[i]]=h[(i+1)%3];pv[h[(i+1)%3]]=h[i];}
 long long B=0;vector<int>c(4*m);
 for(long L=0;L<1L<<m;L++){for(auto&x:c)x=-1;
  for(int x=0;x<4*m;x++)if(c[x]<0){int y=x;do{c[y]=x;int d=y>>1,s=(y&1)^(L>>(d>>1)&1);y=2*(s?pv[d^1]:nx[d^1])+s;}while(y!=x);}
  for(int d=0;d<m;d++){int*p=&c[4*d];B+=p[0]==p[2]||p[0]==p[3]||p[1]==p[2]||p[1]==p[3];}}
 printf("R_%d total bad %lld / 2^%d = %.6f, m/3=%d\n",k,B,m,(double)B/(1L<<m),m/3);}}
