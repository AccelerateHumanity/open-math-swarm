// Local search for small intervals [a,b] in D_S(lambda) with |mu|>=2.  S given by A[j]: i above j iff A[j]<=i<j.
// input: lines "m a.. b.. A.."; usage: small seconds seed < start
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; typedef vector<int> V; mt19937_64 R;
struct St{V a,b,A;};
const U H=0x8888888888888888ULL;
struct E{U w[8];int s;int mu;};
static bool le(const E&x,const E&y,int W){for(int i=0;i<W;i++)if((((y.w[i]|H)-x.w[i])&H)!=H)return false;return true;}
bool valid(const St&s){int m=s.a.size();for(int j=0;j<m;j++)for(int k=s.A[j];k<j;k++){if(s.A[k]<s.A[j]||s.a[k]<s.a[j]||s.b[k]<s.b[j])return false;}return true;}
bool leqw(const V&a,const V&b){int m=a.size(),K=*max_element(a.begin(),a.end())+1;for(int t=1;t<K;t++){int c=0;for(int n=0;n<m;n++){c+=(a[n]>=t)-(b[n]>=t);if(c<0)return false;}}return true;}
// returns size, or -1 if over cap; mu
int solve(const St&s,int cap,int&mu){int m=s.a.size(),K=*max_element(s.a.begin(),s.a.end())+1;vector<E>L;V left(K,0);for(int v:s.a)left[v]++;
 vector<V>ca(m+1,V(K,0)),cb=ca;for(int n=0;n<m;n++)for(int t=0;t<K;t++){ca[n+1][t]=ca[n][t]+(s.a[n]>=t);cb[n+1][t]=cb[n][t]+(s.b[n]>=t);}
 // cells where D_b>0
 vector<V>cell(m+1,V(K,-1));int nc=0;for(int n=1;n<m;n++)for(int t=1;t<K;t++){int d=ca[n][t]-cb[n][t];if(d>7)return -1;if(d>0)cell[n][t]=nc++;}
 if(nc>128)return -1;int W=(nc+15)/16;if(!W)W=1;E cur;memset(&cur,0,sizeof cur);V z(m);vector<V>cz(m+1,V(K,0));bool over=false;
 function<void(int)>rec=[&](int n){if(over)return;if(n==m){if((int)L.size()>=cap){over=true;return;}L.push_back(cur);return;}
  int mx=K;for(int k=s.A[n];k<n;k++)mx=min(mx,z[k]);E sv=cur;
  for(int v=0;v<K&&v<=mx;v++)if(left[v]){bool ok=true;for(int t=1;t<K&&ok;t++){int c=cz[n][t]+(v>=t);cz[n+1][t]=c;if(c>ca[n+1][t]||c<cb[n+1][t])ok=false;else if(cell[n+1][t]>=0){int d=ca[n+1][t]-c,q=cell[n+1][t];cur.w[q/16]|=(U)d<<(4*(q%16));cur.s+=d;}}
   if(ok){z[n]=v;left[v]--;rec(n+1);left[v]++;}cur=sv;}};rec(0);if(over)return -1;
 sort(L.begin(),L.end(),[](const E&x,const E&y){return x.s<y.s;});vector<int>nz;int N=L.size();
 for(int i=0;i<N;i++){int q=i==0;for(int j:nz)if(le(L[j],L[i],W))q-=L[j].mu;L[i].mu=q;if(q)nz.push_back(i);}mu=L.back().mu;return N;}
V norm(V a,const V&ref){ return a;}
void compress(St&s){set<int>v(s.a.begin(),s.a.end());map<int,int>f;int k=0;for(int x:v)f[x]=k++;for(int&x:s.a)x=f[x];for(int&x:s.b)x=f[x];}
bool mutate(St&s){int m=s.a.size();int k=R()%10;
 if(k<3){int i=R()%m,j=R()%m;if(i>j)swap(i,j);if(s.b[i]>=s.b[j])return false;swap(s.b[i],s.b[j]);}
 else if(k<5){int i=R()%m,j=R()%m;if(i>j)swap(i,j);if(s.a[i]<=s.a[j])return false;swap(s.a[i],s.a[j]);}
 else if(k<7){int K=*max_element(s.a.begin(),s.a.end())+1;if(K<3)return false;int v=R()%(K-1);for(int&x:s.a)if(x>v)x--;for(int&x:s.b)if(x>v)x--;}
 else if(k<9){int j=R()%m;s.A[j]=R()%(j+1);}
 else {int j=R()%m;if(s.a[j]!=s.b[j]){ // delete one value from a and b at different places
    int i=R()%m;if(s.b[i]!=s.a[j]||i!=j)return false;}
   s.a.erase(s.a.begin()+j);s.b.erase(s.b.begin()+j);s.A.erase(s.A.begin()+j);for(int k2=j;k2<m-1;k2++)if(s.A[k2]>j)s.A[k2]--;compress(s);}
 return true;}
void pr(const St&s,int n,int mu){printf("size %d mu %d m=%zu a=",n,mu,s.a.size());for(int x:s.a)printf("%d ",x);printf("b=");for(int x:s.b)printf("%d ",x);printf("A=");for(int x:s.A)printf("%d ",x);puts("");fflush(stdout);}
int main(int c,char**v){double T=atof(v[1]);R.seed(atoi(v[2]));vector<St>S0;int m;while(cin>>m){St s;s.a.resize(m);s.b.resize(m);s.A.resize(m);for(int&x:s.a)cin>>x;for(int&x:s.b)cin>>x;for(int&x:s.A)cin>>x;S0.push_back(s);}
 time_t t0=time(0);int glob=1e9;while(time(0)-t0<T){St s=S0[R()%S0.size()];int mu;int n=solve(s,40000,mu);if(n<0||abs(mu)<2){continue;}
  int stall=0;while(stall<6000&&time(0)-t0<T){St t=s;int r=1+R()%3;bool ok=true;while(r--)ok=ok&&mutate(t);stall++;if(!ok)continue;if(!valid(t)||!leqw(t.a,t.b))continue;int mu2;int n2=solve(t,n+n/50+3,mu2);if(n2<0||abs(mu2)<2)continue;if(n2<n)stall=0;s=t;n=n2;mu=mu2;if(n<glob){glob=n;pr(s,n,mu);}}
 }}
