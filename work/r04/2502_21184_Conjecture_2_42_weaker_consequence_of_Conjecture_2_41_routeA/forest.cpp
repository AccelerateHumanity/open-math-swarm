// Random intervals [a,b] in D_S(lambda) for random consistent forests on m nodes and random lambda.
// S is given by A[j]: the elements >= j in S are the integers A[j]..j. mu(a,x) for all x in [a,b];
// if betti=1 also the total reduced mod-2 Betti number of the open interval (a,b).
// usage: forest m seconds seed cap betti
#include <bits/stdc++.h>
using namespace std; int m,q; int A[20],d[20],a[20],b[20],fa[20][8],fb[20][8],cntv[8]; size_t cap; bool over; long nodes;
struct El{int s;array<unsigned char,96>f;array<signed char,16>d;}; vector<El> L; mt19937_64 R; int rn(int k){return R()%k;}
// values 0..q-1; f[n][c]=#{i<=n:d_i>=c}, c=1..q-1 ; a<=b iff f_a>=f_b
void cf(int*d,int f[][8]){for(int c=1;c<q;c++){int s=0;for(int n=0;n<m;n++){s+=d[n]>=c;f[n][c]=s;}}}
int cur[20][8];
void rec(int n){ if(over)return; if(++nodes>3000000){over=true;return;}
 if(n==m){ if(L.size()>=cap){over=true;return;} El e;e.f.fill(0);e.s=0;int k=0;for(int i=0;i<m-1;i++)for(int c=1;c<q;c++){e.f[k++]=fa[i][c]-cur[i][c];e.s+=e.f[k-1];}for(int i=0;i<m;i++)e.d[i]=d[i];L.push_back(e);return;}
 int up=q-1;for(int i=A[n];i<n;i++)up=min(up,d[i]);
 for(int v=0;v<=up;v++)if(cntv[v]){bool ok=true;for(int c=1;c<q;c++){int w=(n?cur[n-1][c]:0)+(v>=c);cur[n][c]=w;if(w>fa[n][c]||w<fb[n][c]){ok=false;break;}}
  if(ok){cntv[v]--;d[n]=v;rec(n+1);cntv[v]++;}}}
inline bool le(const El&x,const El&y,int B){for(int k=0;k<B;k+=32){bool g=false;for(int i=0;i<32;i++)g|=x.f[k+i]>y.f[k+i];if(g)return false;}return true;}
bool dom(int*d){for(int j=0;j<m;j++)for(int i=A[j];i<j;i++)if(d[i]<d[j])return false;return true;}
// total reduced Betti number over GF(2) of the order complex of the open interval; -1 if too large
int betti(vector<vector<char>> G){ int N=G.size();vector<char>al(N,1);bool ch=true;int left=N;
 while(ch){ch=false;for(int x=0;x<N;x++)if(al[x]){ // beat point: strict up-set has a minimum or strict down-set a maximum
   for(int dir=0;dir<2&&al[x];dir++){int best=-1,cnt=0;auto lt=[&](int i,int j){return dir?G[j][i]:G[i][j];};
    vector<int>s;for(int y=0;y<N;y++)if(al[y]&&lt(x,y))s.push_back(y);if(s.empty())continue;
    for(int y:s){bool mn=true;for(int z:s)if(z!=y&&!lt(y,z)){mn=false;break;}if(mn){best=y;break;}}
    if(best>=0){al[x]=0;left--;ch=true;}}}}
 if(left==0)return 1; if(left==1)return 0; vector<int>v;for(int i=0;i<N;i++)if(al[i])v.push_back(i);
 vector<vector<vector<int>>>C(1);C[0].push_back({});size_t tot=0;
 for(;;){vector<vector<int>>nx;for(auto&c:C.back())for(int y:v)if(c.empty()||G[c.back()][y]){auto e=c;e.push_back(y);nx.push_back(e);}tot+=nx.size();if(tot>12000)return -1;if(nx.empty())break;C.push_back(nx);}
 int D=C.size();vector<int>rk(D+1,0);for(int k=1;k<D;k++){map<vector<int>,int>id;for(auto&c:C[k-1]){int s=id.size();id[c]=s;}
  unordered_map<int,vector<int>>piv;for(auto&c:C[k]){vector<int>col;for(int i=0;i<k;i++){auto e=c;e.erase(e.begin()+i);col.push_back(id[e]);}sort(col.begin(),col.end());
   while(!col.empty()){auto it=piv.find(col.back());if(it==piv.end()){piv[col.back()]=col;rk[k]++;break;}vector<int>t;set_symmetric_difference(col.begin(),col.end(),it->second.begin(),it->second.end(),back_inserter(t));col.swap(t);}}}
 int b=0;for(int k=0;k<D;k++)b+=(int)C[k].size()-rk[k]-rk[k+1];return b;}
int main(int n,char**V){m=atoi(V[1]);double T=atof(V[2]);R.seed(atoi(V[3]));cap=atol(V[4]);int bt=atoi(V[5]);time_t t0=time(0);map<int,long>h,hb;long tests=0,ov=0,top=0;size_t mx=0;set<int>seen;
 while(time(0)-t0<T){ q=3+rn(4);if(q>m-1)q=m-1; if((m-1)*(q-1)>90)continue; int pr=rn(80);for(int j=0;j<m;j++){A[j]=j;while(A[j]>0&&rn(100)<pr)A[j]=A[A[j]-1];}
  // random S-dominant a: random filling then repair by sorting along S
  for(int i=0;i<m;i++)a[i]=i<q?i:rn(q); shuffle(a,a+m,R); if(rn(2)){for(int t=0;t<m;t++){int i=rn(m),j=rn(m);if(i>j)swap(i,j);if(a[i]<a[j])swap(a[i],a[j]);}}
  for(int r=0;r<m;r++)for(int j=0;j<m;j++)for(int i=A[j];i<j;i++)if(a[i]<a[j])swap(a[i],a[j]); if(!dom(a))continue;
  copy(a,a+m,b);int st=2+rn(m+3);for(int t=0;t<st*8&&st;t++){int i=rn(m-1),j=i+1+rn(m-1-i);if(b[i]>b[j]){swap(b[i],b[j]);if(!dom(b))swap(b[i],b[j]);else st--;}}
  cf(a,fa);cf(b,fb);fill(cntv,cntv+8,0);for(int i=0;i<m;i++)cntv[a[i]]++;L.clear();over=false;nodes=0;rec(0);if(over){ov++;continue;} size_t N=L.size();if(N<4)continue;
  sort(L.begin(),L.end(),[](const El&x,const El&y){return x.s<y.s;});int B=(m-1)*(q-1);vector<int>mu(N);tests++;mx=max(mx,N);
  for(size_t x=0;x<N;x++){int s=0;for(size_t y=0;y<x;y++)if(mu[y]&&le(L[y],L[x],B))s+=mu[y];mu[x]=x?-s:1;h[mu[x]]++;
   if(abs(mu[x])>1&&seen.insert(mu[x]).second){printf("FOUND mu=%d m=%d A:",mu[x],m);for(int i=0;i<m;i++)printf(" %d",A[i]);printf(" a:");for(int i=0;i<m;i++)printf(" %d",a[i]);printf(" b:");for(int i=0;i<m;i++)printf(" %d",L[x].d[i]);puts("");fflush(stdout);}}
  if(mu[N-1])top++;
  if(bt&&N<=bt){vector<vector<char>>G(N-2,vector<char>(N-2));for(size_t i=1;i+1<N;i++)for(size_t j=i+1;j+1<N;j++)G[i-1][j-1]=le(L[i],L[j],B);int z=betti(G);hb[z]++;if(z>1&&seen.insert(1000+z).second){printf("BETTI %d mu=%d m=%d A:",z,mu[N-1],m);for(int i=0;i<m;i++)printf(" %d",A[i]);printf(" a:");for(int i=0;i<m;i++)printf(" %d",a[i]);printf(" b:");for(int i=0;i<m;i++)printf(" %d",b[i]);puts("");fflush(stdout);}}
 }
 printf("m=%d tests %ld over %ld maxN %zu top-nonzero %ld mu:",m,tests,ov,mx,top);for(auto&k:h)printf(" [%d]=%ld",k.first,k.second);printf(" betti:");for(auto&k:hb)printf(" [%d]=%ld",k.first,k.second);puts("");}
