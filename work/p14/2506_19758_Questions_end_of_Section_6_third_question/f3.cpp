// F_3, n=4 (run: f3 3 4): enumerates Lie brackets with [e1,e2]=e3, builds the nilpotent graph
// from its definition and tests whether it is bipartite.  usage: enum q n   (q prime)
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <string>
#include <cstring>
using namespace std; typedef vector<int> V;
int q,n,N; vector<V> el; int sc[5][5][5];
int enc(const V&v){int r=0;for(int i=n-1;i>=0;i--)r=r*q+v[i];return r;}
V br(const V&a,const V&b){V r(n,0);for(int i=0;i<n;i++)if(a[i])for(int j=0;j<n;j++)if(b[j])for(int k=0;k<n;k++)r[k]+=a[i]*b[j]*sc[i][j][k];for(int&x:r)x%=q;return r;}
int inv(int a){for(int b=1;b<q;b++)if(a*b%q==1)return b;return 0;}
struct Sp{vector<V> b;vector<int>p;bool add(V v){for(size_t i=0;i<b.size();i++){int c=v[p[i]];if(c)for(int k=0;k<n;k++)v[k]=(v[k]+(q-c)*b[i][k])%q;}
 int s=0;while(s<n&&!v[s])s++;if(s==n)return false;int c=inv(v[s]);for(int&x:v)x=x*c%q;b.push_back(v);p.push_back(s);return true;}};
bool nilp(const V&x,const V&y){Sp S;S.add(x);S.add(y);
 for(size_t i=0;i<S.b.size();i++)for(size_t j=0;j<i;j++)S.add(br(S.b[i],S.b[j]));
 vector<V> cur=S.b;size_t d=cur.size();while(d){Sp T;for(auto&u:cur)for(auto&v:S.b)T.add(br(u,v));if(T.b.size()==d)return false;cur=T.b;d=cur.size();}return true;}
int main(int c,char**a){q=atoi(a[1]);n=atoi(a[2]);N=1;for(int i=0;i<n;i++)N*=q;
 for(int m=0;m<N;m++){V v(n);int t=m;for(int i=0;i<n;i++){v[i]=t%q;t/=q;}el.push_back(v);}
 // n=4, [e1,e2]=e3; [e3,e4] is forced by Jacobi(1,2,4)
 long long T=1;for(int i=0;i<16;i++)T*=q;long long lie=0,bip=0,nn=0;map<string,long long> cnt;
 auto set=[&](int i,int j,const V&v){for(int k=0;k<n;k++){sc[i][j][k]=v[k];sc[j][i][k]=(q-v[k])%q;}};
 for(long long m=0;m<T;m++){long long t=m;memset(sc,0,sizeof sc);set(0,1,V{0,0,1,0});
  set(0,2,el[t%N]);t/=N;set(1,2,el[t%N]);t/=N;
  set(0,3,el[t%N]);t/=N;set(1,3,el[t%N]);
  {int w[4];for(int l=0;l<4;l++){w[l]=0;for(int r=0;r<4;r++)w[l]+=sc[1][3][r]*sc[0][r][l]+(q-1)*sc[0][3][r]*sc[1][r][l];w[l]%=q;}set(2,3,V(w,w+4));}
  bool ok=true;for(int i=0;i<n&&ok;i++)for(int j=i+1;j<n&&ok;j++)for(int k=j+1;k<n&&ok;k++)for(int l=0;l<n&&ok;l++){int s=0;for(int r=0;r<n;r++)s+=sc[i][j][r]*sc[r][k][l]+sc[j][k][r]*sc[r][i][l]+sc[k][i][r]*sc[r][j][l];if(s%q)ok=false;}
  if(!ok)continue;lie++;
  // necessary condition for q=3: an element with |C(x)|>3 must be an Engel element of every ad y
  if(q==3){bool bad=false;for(int x=1;x<N&&!bad;x++){int c=0;for(int y=0;y<N;y++)c+=enc(br(el[x],el[y]))==0;if(c>3){for(int y=0;y<N&&!bad;y++){V v=el[x];for(int k=0;k<n;k++)v=br(el[y],v);if(enc(v))bad=true;}}}if(bad)continue;}
  // table of nilpotent pairs
  static vector<char> A;A.assign(N*N,0);for(int x=0;x<N;x++)for(int y=0;y<=x;y++)A[x*N+y]=A[y*N+x]=nilp(el[x],el[y]);
  V nil(N,1);int nv=0;for(int x=0;x<N;x++){for(int y=0;y<N;y++)if(!A[x*N+y])nil[x]=0;nv+=!nil[x];}
  if(!nv)continue;nn++;
  V col(N,-1);bool b=true;int e=0,comp=0;for(int s=0;s<N&&b;s++)if(!nil[s]&&col[s]<0){comp++;col[s]=0;V st{s};while(!st.empty()&&b){int x=st.back();st.pop_back();for(int y=0;y<N;y++)if(y!=x&&!nil[y]&&A[x*N+y]){e++;if(col[y]<0){col[y]=1-col[x];st.push_back(y);}else if(col[y]==col[x]){b=false;break;}}}}
  if(!b)continue;bip++;
  // invariants: vertices, edges, dim L', dim L'', dim centre
  Sp D1,D2;for(int i=0;i<n;i++)for(int j=0;j<i;j++)D1.add(br(el[enc([&]{V v(n,0);v[i]=1;return v;}())],[&]{V v(n,0);v[j]=1;return v;}()));
  for(auto&u:D1.b)for(auto&v:D1.b)D2.add(br(u,v));int z=0;for(int x=0;x<N;x++){bool cc=true;for(int y=0;y<N&&cc;y++)if(enc(br(el[x],el[y])))cc=false;z+=cc;}
  int cd=0;/* number of commuting ordered pairs */for(int x=0;x<N;x++)for(int y=0;y<N;y++)cd+=enc(br(el[x],el[y]))==0;
  char s[200];sprintf(s,"V=%d E=%d comps=%d dimL'=%zu dimL''=%zu |Z|=%d commuting=%d",nv,e/2,comp,D1.b.size(),D2.b.size(),z,cd);cnt[s]++;}
 printf("q=%d n=%d: Lie brackets %lld, passed prefilter, graph nonempty %lld, bipartite %lld\n",q,n,lie,nn,bip);for(auto&p:cnt)printf("  %s : %lld brackets\n",p.first.c_str(),p.second);}
