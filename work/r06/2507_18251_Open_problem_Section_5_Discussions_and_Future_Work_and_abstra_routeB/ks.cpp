// Goods: K large-for-all, S small-for-all. n agents, integer pairs (a_i,b_i). Look for instances without EFX+PO.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int n,K,S; int a[8],b[8]; int x[8],y[8]; ll cnt; int lim;
bool dominated(){ // DP over agents on sum dx -> min sum dy, best strictness
  const int INF=1e9; static int D[2][201]; static int G[2][201]; int off=100;
  for(int s=0;s<=200;s++)D[0][s]=INF; D[0][off]=0;G[0][off]=0;
  // lexicographic (min dy, max strict)
  for(int i=0;i<n;i++){ int p=i&1,q=p^1; for(int s=0;s<=200;s++)D[q][s]=INF;
    for(int s=off-K;s<=off+K;s++) if(D[p][s]<INF) for(int d=-x[i];d<=K-x[i];d++){ if(s+d<off-K||s+d>off+K)continue;
      int v=-a[i]*d; int c=v>=0?(v+b[i]-1)/b[i]:-((-v)/b[i]); if(c<-y[i])c=-y[i]; int g=(a[i]*d+b[i]*c)>0; 
      int nd=D[p][s]+c, ng=G[p][s]|g; if(nd<D[q][s+d]||(nd==D[q][s+d]&&ng>G[q][s+d])){D[q][s+d]=nd;G[q][s+d]=ng;} } }
  int e=n&1; return D[e][off]<0||(D[e][off]==0&&G[e][off]);
}
bool envyok(int i,int j){ // i toward j
  if(x[j]+y[j]==0) return true; int v=a[i]*x[j]+b[i]*y[j]-(y[j]?b[i]:a[i]); return a[i]*x[i]+b[i]*y[i]>=v; }
bool recy(int i,int left){ if(i==n){ if(left)return false; if(dominated())return false; return true; }
  for(int t=(i==n-1?left:0);t<=left;t++){ y[i]=t; bool ok=true; for(int j=0;j<i&&ok;j++) ok=envyok(i,j)&&envyok(j,i); if(ok&&recy(i+1,left-t))return true; } return false; }
bool recx(int i,int left){ if(i==n){ return left==0&&recy(0,S); }
  for(int t=(i==n-1?left:0);t<=left;t++){ x[i]=t; if(recx(i+1,left-t))return true; } return false; }
int main(int c,char**v){ n=atoi(v[1]); int Kmax=atoi(v[2]),Smax=atoi(v[3]); 
  vector<pair<int,int>> R={{21,20},{5,4},{4,3},{3,2},{5,3},{7,4},{2,1},{9,4},{5,2},{8,3},{3,1},{7,2},{4,1},{5,1},{7,1},{40,1}};
  if(c>4){ R.clear(); for(int k=4;k+1<c;k+=2)R.push_back({atoi(v[k]),atoi(v[k+1])}); }
  vector<int> id(n,0); ll tot=0,bad=0;
  while(1){ for(int i=0;i<n;i++){a[i]=R[id[i]].first;b[i]=R[id[i]].second;}
    for(K=1;K<=Kmax;K++)for(S=0;S<=Smax;S++){ tot++; if(!recx(0,K)){ bad++; if(bad<=20){printf("BAD K=%d S=%d r=",K,S);for(int i=0;i<n;i++)printf("%d/%d ",a[i],b[i]);puts("");fflush(stdout);} } }
    int p=n-1; while(p>=0&&id[p]==(int)R.size()-1)p--; if(p<0)break; int z=id[p]+1; for(int q=p;q<n;q++)id[q]=z; }
  printf("n=%d tot %lld bad %lld\n",n,tot,bad); }
