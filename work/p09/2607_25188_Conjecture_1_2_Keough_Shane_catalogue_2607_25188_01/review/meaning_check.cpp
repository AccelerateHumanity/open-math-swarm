// Literal transcription of the Lean definitions, all labelled graphs with n <= 7.
// Checks: the inequality, sharpness of the bound, and the value at K_{floor,ceil}.
#include <cstdio>
#include <vector>
#include <utility>
int dom(int n,const unsigned*a){int c=0;for(unsigned S=0;S<(1u<<n);S++){bool ok=true;
 for(int v=0;v<n&&ok;v++) ok=(S>>v&1)||(a[v]&S); c+=ok;} return c;}
int main(){for(int n=0;n<=7;n++){std::vector<std::pair<int,int>>e;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)e.push_back({i,j});
 long R=2L*((1<<(n/2))-1)*((1<<((n+1)/2))-1)+2;int mx=-1;long eq=0,bad=0;int kb=-1;
 unsigned full=(1u<<n)-1,A=(1u<<(n/2))-1;
 for(unsigned long g=0;g<(1ul<<e.size());g++){unsigned a[8]={0},b[8]={0};
  for(size_t k=0;k<e.size();k++)if(g>>k&1){a[e[k].first]|=1u<<e[k].second;a[e[k].second]|=1u<<e[k].first;}
  bool bal=true;for(int v=0;v<n;v++){b[v]=full&~a[v]&~(1u<<v);if(a[v]!=((A>>v&1)?(full&~A):A))bal=false;}
  int s=dom(n,a)+dom(n,b);if(s>mx)mx=s;eq+=s==R;bad+=s>R;if(bal)kb=s;}
 printf("n=%d graphs=%lu bound=%ld max=%d violations=%ld equality(labelled)=%ld K_balanced=%d\n",n,1ul<<e.size(),R,mx,bad,eq,kb);}}
