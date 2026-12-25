// Full count of 3-good partitions of [n], n = 3^t-6: place the largest free element, then a partner
// by increasing size; no early stop. Independent of ../count.cpp.
#include <cstdio>
#include <cstdlib>
#include <vector>
int n; std::vector<char> used; long long cnt=0,nodes=0;
void go(int m){
  while(m && used[m]) --m;
  ++nodes; if(!m){++cnt;return;}
  used[m]=1;
  for(long s=1;s<=3L*n;s*=3){ long r=s-m; if(r<0) continue; if(r==0){go(m-1);continue;}
    if(r<m && !used[r]){used[r]=1;go(m-1);used[r]=0;}
    for(long a=1;2*a<r;++a){long b=r-a; if(b>=m||used[a]||used[b])continue; used[a]=used[b]=1;go(m-1);used[a]=used[b]=0;}
  }
  used[m]=0;
}
int main(int c,char**v){for(int i=1;i<c;i++){n=atoi(v[i]);used.assign(n+1,0);cnt=nodes=0;go(n);printf("n=%d count=%lld nodes=%lld\n",n,cnt,nodes);fflush(stdout);}}
