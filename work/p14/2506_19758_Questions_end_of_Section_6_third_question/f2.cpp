// F_2, dimension n (4 or 5): all Lie brackets with [e1,e2]=e3, bipartite nilpotent graph test.
// Any L in which some [x,y] is outside span(x,y) has such a basis.
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
using namespace std; typedef unsigned u; int n; u N; u D[5][5]; // D[i][j]=[e_i,e_j]
static inline u ap(const u*M,u v){u r=0;while(v){int i=__builtin_ctz(v);r^=M[i];v&=v-1;}return r;}
u T[32][32];
struct Sp{u b[5];int d=0;bool add(u v){for(int i=0;i<d;i++)if((v^b[i])<v)v^=b[i];if(!v)return false;b[d++]=v;for(int i=d-1;i>0&&b[i]>b[i-1];i--)swap(b[i],b[i-1]);return true;}};
bool nilp(u x,u y){vector<u> g;Sp S;if(S.add(x))g.push_back(x);if(S.add(y))g.push_back(y);for(size_t i=0;i<g.size();i++)for(size_t j=0;j<i;j++){u z=T[g[i]][g[j]];if(S.add(z))g.push_back(z);}
 vector<u> c=g;while(!c.empty()){Sp Q;vector<u> h;for(u a:c)for(u b:g){u z=T[a][b];if(Q.add(z))h.push_back(z);}if(h.size()==c.size())return false;c=h;}return true;}
map<vector<int>,long long> res;long long lie=0,pre=0;
void test(){lie++;for(u x=0;x<N;x++){u A[5];for(int j=0;j<n;j++){A[j]=0;for(int i=0;i<n;i++)if(x>>i&1)A[j]^=D[i][j];}T[x][0]=0;for(u y=1;y<N;y++)T[x][y]=T[x][y&(y-1)]^A[__builtin_ctz(y)];}
 for(u x=1;x<N;x++){int c=0;for(u y=0;y<N;y++)c+=!T[x][y];if(c>4){bool E=true;for(u y=0;y<N&&E;y++){u v=x;for(int k=0;k<n;k++)v=T[y][v];if(v)E=false;}if(!E)return;}}
 pre++;static bool A[32][32];bool nil[32];int nv=0;for(u x=0;x<N;x++)for(u y=0;y<=x;y++)A[x][y]=A[y][x]=nilp(x,y);
 for(u x=0;x<N;x++){nil[x]=true;for(u y=0;y<N;y++)nil[x]&=A[x][y];nv+=!nil[x];}if(!nv)return;
 int col[32],e=0;for(u x=0;x<N;x++)col[x]=-1;for(u s=0;s<N;s++)if(!nil[s]&&col[s]<0){col[s]=0;vector<u> st{s};while(!st.empty()){u x=st.back();st.pop_back();for(u y=0;y<N;y++)if(y!=x&&!nil[y]&&A[x][y]){e++;if(col[y]<0){col[y]=!col[x];st.push_back(y);}else if(col[y]==col[x])return;}}}
 int z=0;for(u x=0;x<N;x++){bool c=true;for(u y=0;y<N;y++)c&=!T[x][y];z+=c;}Sp S;for(u x=0;x<N;x++)for(u y=0;y<N;y++)S.add(T[x][y]);
 res[{nv,e/2,S.d,z}]++;}
bool jac(int a,int b,int c){return !(ap(D[a],D[b][c])^ap(D[b],D[c][a])^ap(D[c],D[a][b]));}
int main(int c,char**a){n=atoi(a[1]);N=1u<<n;int m=n-2;u L=1u<<(n*m),W=N-1;
 for(u p=0;p<L;p++){for(int j=0;j<m;j++)D[0][j+2]=p>>(n*j)&W;D[0][0]=0;D[0][1]=4;
  for(u q=0;q<L;q++){for(int j=0;j<m;j++)D[1][j+2]=q>>(n*j)&W;D[1][0]=4;D[1][1]=0;
   if(ap(D[0],D[1][2])!=ap(D[1],D[0][2]))continue;
   D[2][0]=D[0][2];D[2][1]=D[1][2];D[2][2]=0;
   for(int j=3;j<n;j++){D[2][j]=ap(D[0],D[1][j])^ap(D[1],D[0][j]);D[j][0]=D[0][j];D[j][1]=D[1][j];D[j][2]=D[2][j];D[j][j]=0;}
   for(u r=0;r<(n==5?N:1);r++){if(n==5)D[3][4]=D[4][3]=r;bool ok=true;
    for(int i=0;i<n&&ok;i++)for(int j=i+1;j<n&&ok;j++)for(int k=j+1;k<n&&ok;k++)ok=jac(i,j,k);
    if(ok)test();}}}
 printf("F_2 n=%d: brackets with [e1,e2]=e3: %lld, after prefilter %lld\n",n,lie,pre);for(auto&x:res){printf(" V=%d E=%d dimL'=%d |Z|=%d: %lld\n",x.first[0],x.first[1],x.first[2],x.first[3],x.second);}
 if(res.empty())puts(" no bipartite graph");}
