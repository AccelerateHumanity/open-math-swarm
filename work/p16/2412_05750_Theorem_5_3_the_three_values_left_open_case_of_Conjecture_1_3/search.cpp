// Flat-histogram (Wang-Landau) walk on Hamiltonian paths of the circulant graph on Z_v
// with edge lengths 1,6,18. Move: Posa rotation at a random end. Records the first path seen
// for every (a,b,c). usage: search v seconds seed > out ; output "v a b c p0 p1 ..."
#include <bits/stdc++.h>
using namespace std;
int main(int n,char**A){int v=atoi(A[1]);double T=atof(A[2]);mt19937_64 R(atoi(A[3]));
 int S[3]={1,6,18};vector<int>len(v,-1);for(int i=0;i<3;i++){len[S[i]]=i;len[v-S[i]]=i;}
 vector<int>p(v),q(v);for(int i=0;i<v;i++)p[i]=q[i]=i;
 int c[3]={v-1,0,0};int m=v;vector<double>g(m*m,0);vector<vector<int>>f(m*m);double lf=1;
 int need=(v-2)*(v-3)/2,got=0;auto t0=time(0);
 for(long long it=1;;it++){
  if((it&0xfffff)==0){if(time(0)-t0>T||got==need)break;if((it&0xfffffff)==0&&lf>0.02)lf*=0.8;}
  unsigned long long r=R();int e=r&1;int s=S[(r>>8)%3];if(r&2)s=v-s;
  int en=e?p[v-1]:p[0];int w=(en+s)%v;int i=q[w];int L=len[s];
  int o; if(e){if(i==v-2)continue;o=len[(p[i+1]-p[i]+v)%v];}else{if(i==1)continue;o=len[(p[i]-p[i-1]+v)%v];}
  int d[3]={c[0],c[1],c[2]};d[o]--;d[L]++;
  int x=c[1]*m+c[2],y=d[1]*m+d[2];
  double u=(R()>>11)*0x1p-53;
  if(g[y]<=g[x]||u<exp(g[x]-g[y])){
   if(e)reverse(p.begin()+i+1,p.end());else reverse(p.begin(),p.begin()+i);
   int lo=e?i+1:0,hi=e?v:i;for(int k=lo;k<hi;k++)q[p[k]]=k;
   c[0]=d[0];c[1]=d[1];c[2]=d[2];x=y;
   if(f[x].empty()){f[x]=p;if(c[0]&&c[1]&&c[2])got++;}
  }
  g[x]+=lf;
 }
 fprintf(stderr,"v=%d got %d of %d\n",v,got,need);
 for(int b=1;b<v;b++)for(int k=1;b+k<v-1;k++){auto&P=f[b*m+k];if(P.empty()){fprintf(stderr,"missing %d %d %d\n",v-1-b-k,b,k);continue;}
  printf("%d %d %d %d",v,v-1-b-k,b,k);for(int z:P)printf(" %d",z);puts("");}
}
