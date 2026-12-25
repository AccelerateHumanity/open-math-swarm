#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// target m. prime p, window length L (<= p+1) of a i^2+b i mod p (integer values 0..p-1),
// then try appending k = m-L columns at end (DFS) with values in [lo, lo+m-1], lo in [-(m-p),0].
int m,p,L,n; int f[1000]; 
// diff table: used[h][d+OFF]
#define OFF 1000
static unsigned char used[1000][2001];
int lo;
long nodes=0;
int dfs(int pos){
  if(pos==m) return 1;
  for(int v=lo;v<=lo+m-1;v++){
    int ok=1;
    for(int j=0;j<pos;j++){ if(used[pos-j][v-f[j]+OFF]){ok=0;break;} }
    if(!ok) continue;
    // also check duplicates among new diffs at same lag: each lag gets one new diff -> fine
    for(int j=0;j<pos;j++) used[pos-j][v-f[j]+OFF]=1;
    f[pos]=v;
    if(dfs(pos+1)) return 1;
    for(int j=0;j<pos;j++) used[pos-j][v-f[j]+OFF]=0;
    if(++nodes>2000000) return 0;
  }
  return 0;
}
int main(int argc,char**argv){
  m=atoi(argv[1]); p=atoi(argv[2]); L=atoi(argv[3]);
  for(int a=1;a<p;a++) for(int b=0;b<p;b++){
    for(int i=0;i<L;i++) f[i]=(int)(((long)a*i*i+(long)b*i)%p);
    // check sonar of window (should be)
    for(lo=-(m-p);lo<=0;lo++){
      memset(used,0,sizeof(used));
      int bad=0;
      for(int i=0;i<L&&!bad;i++) for(int j=0;j<i;j++){ int d=f[i]-f[j]+OFF; if(used[i-j][d]){bad=1;break;} used[i-j][d]=1; }
      if(bad){printf("window not sonar?\n");return 1;}
      nodes=0;
      if(dfs(L)){ printf("FOUND m=%d p=%d a=%d b=%d lo=%d :",m,p,a,b,lo); for(int i=0;i<m;i++)printf(" %d",f[i]-lo); printf("\n"); return 0;}
    }
  }
  printf("none m=%d p=%d L=%d\n",m,p,L);
}
