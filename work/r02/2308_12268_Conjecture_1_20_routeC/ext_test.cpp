// Test: every P^(m)-free family G of r-sets of [n] is independent in matroid of L_U (generic U codim r(m-1)):
// i.e. no nonzero element of Lambda^r U is supported in G. Equivalently the columns outside G of the
// matrix of Lambda^r U have full row rank C(n-d,r).
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; const u64 p=2147483629ULL; mt19937_64 rng(1);
u64 pw(u64 a,u64 e){u64 r=1;for(;e;e>>=1,a=a*a%p)if(e&1)r=r*a%p;return r;}
int r,m,n,d; vector<vector<int>> E; vector<int> eps; map<vector<int>,int> id;
vector<vector<int>> K; // cliques containing structure
u64 det(vector<vector<u64>>a){int k=a.size();u64 D=1;for(int c=0;c<k;c++){int q=c;while(q<k&&!a[q][c])q++;if(q==k)return 0;if(q!=c)swap(a[q],a[c]),D=(p-D)%p;D=D*a[c][c]%p;u64 iv=pw(a[c][c],p-2);for(int i=c+1;i<k;i++)if(a[i][c]){u64 f=a[i][c]*iv%p;for(int j=c;j<k;j++)a[i][j]=(a[i][j]+(p-f)*a[c][j])%p;}}return D;}
void subs(int N,int k,vector<vector<int>>&o){vector<int>c(k);iota(c.begin(),c.end(),0);while(1){o.push_back(c);int i=k-1;while(i>=0&&c[i]==N-k+i)i--;if(i<0)break;c[i]++;for(int j=i+1;j<k;j++)c[j]=c[j-1]+1;}}
int main(int c,char**v){r=atoi(v[1]);m=atoi(v[2]);n=atoi(v[3]);string s=v[4];int T=atoi(v[5]);int mode=c>6?atoi(v[6]):0;rng.seed(c>7?atoi(v[7]):1);
 for(char ch:s)eps.push_back(ch=='+'?1:-1);d=r*(m-1);subs(n,r,E);for(int i=0;i<(int)E.size();i++)id[E[i]]=i;
 vector<vector<int>>S;subs(n,r*m,S);vector<vector<int>>inc(E.size());
 for(auto&x:S){vector<int>k;for(int j=0;j<m;j++){vector<int>e(r);for(int i=0;i<r;i++)e[i]=x[i*m+(eps[i]>0?j:m-1-j)];k.push_back(id[e]);}for(int q:k)inc[q].push_back(K.size());K.push_back(k);}
 vector<vector<int>>R;subs(n-d,r,R);int nR=R.size(),nE=E.size();
 vector<vector<u64>>U(n-d,vector<u64>(n));
 if(mode==0)for(auto&x:U)for(auto&y:x)y=rng()%p;
 else{ // moment curve annihilator is GRS: u_i(x)=x^i * c_x
  vector<u64>pt(n),cc(n);for(int i=0;i<n;i++){pt[i]=i+1;}
  for(int i=0;i<n;i++){u64 q=1;for(int j=0;j<n;j++)if(j!=i)q=q*((pt[i]+p-pt[j])%p)%p;cc[i]=pw(q,p-2);}
  for(int i=0;i<n-d;i++)for(int j=0;j<n;j++)U[i][j]=pw(pt[j],i)*cc[j]%p;}
 vector<vector<u64>>M(nR,vector<u64>(nE));
 for(int i=0;i<nR;i++)for(int j=0;j<nE;j++){vector<vector<u64>>a(r,vector<u64>(r));for(int x=0;x<r;x++)for(int y=0;y<r;y++)a[x][y]=U[R[i][x]][E[j][y]];M[i][j]=det(a);}
 int fail=0;map<int,int>sz,fs;
 for(int t=0;t<T;t++){vector<int>o(nE);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),rng);
  // bias: sort by a random weight mixture for structured families
  if(t%3){vector<double>w(nE);vector<double>vw(n);for(auto&x:vw)x=(rng()%1000)/1000.;for(int i=0;i<nE;i++){double a=0;if(t%3==1)for(int x:E[i])a+=vw[x];else{vector<double>g;for(int j=0;j<r;j++)a+=0;int mn=n;for(int j=0;j+1<r;j++)mn=min(mn,E[i][j+1]-E[i][j]);a=mn+(rng()%1000)/500.;}w[i]=a;}sort(o.begin(),o.end(),[&](int a,int b){return w[a]<w[b];});}
  vector<char>cnt(K.size(),0),in(nE,0);int g=0;
  for(int e:o){bool ok=1;for(int k:inc[e])if(cnt[k]==m-1){ok=0;break;}if(ok){in[e]=1;g++;for(int k:inc[e])cnt[k]++;}}
  sz[g]++;vector<int>out;for(int i=0;i<nE;i++)if(!in[i])out.push_back(i);
  vector<vector<u64>>A(nR,vector<u64>(out.size()));for(int i=0;i<nR;i++)for(size_t j=0;j<out.size();j++)A[i][j]=M[i][out[j]];
  int rk=0;for(size_t cc=0;cc<out.size()&&rk<nR;cc++){int q=rk;while(q<nR&&!A[q][cc])q++;if(q==nR)continue;swap(A[q],A[rk]);u64 iv=pw(A[rk][cc],p-2);for(int i=rk+1;i<nR;i++)if(A[i][cc]){u64 f=(p-A[i][cc]*iv%p)%p;for(size_t j=cc;j<out.size();j++)A[i][j]=(A[i][j]+f*A[rk][j])%p;}rk++;}
  if(rk<nR){fail++;fs[g]++;}
 }
 printf("r%d m%d n%d %s mode%d: bound %d fails %d/%d sizes:",r,m,n,s.c_str(),mode,nE-nR,fail,T);for(auto&x:sz)printf(" %d:%d(%d)",x.first,x.second,fs[x.first]);puts("");}
