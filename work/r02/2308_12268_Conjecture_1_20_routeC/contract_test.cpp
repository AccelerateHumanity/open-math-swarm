// For random maximal P^(m)-free G: is there v with |H_v| <= C(n-1,r-1)-C(n-1-d,r-1), H_v=edges lost when merging v,v+1
#include <bits/stdc++.h>
using namespace std; mt19937_64 rng(1);
void subs(int N,int k,vector<vector<int>>&o){vector<int>c(k);iota(c.begin(),c.end(),0);while(1){o.push_back(c);int i=k-1;while(i>=0&&c[i]==N-k+i)i--;if(i<0)break;c[i]++;for(int j=i+1;j<k;j++)c[j]=c[j-1]+1;}}
long C(int n,int k){if(n<k||n<0)return 0;long x=1;for(int i=0;i<k;i++)x=x*(n-i)/(i+1);return x;}
int main(int c,char**v){int r=atoi(v[1]),m=atoi(v[2]),n=atoi(v[3]);string s=v[4];int T=atoi(v[5]);int d=r*(m-1);
 vector<vector<int>>E,S,K;subs(n,r,E);map<vector<int>,int>id;for(int i=0;i<(int)E.size();i++)id[E[i]]=i;int nE=E.size();
 subs(n,r*m,S);vector<vector<int>>inc(nE);
 for(auto&x:S){vector<int>k;for(int j=0;j<m;j++){vector<int>e(r);for(int i=0;i<r;i++)e[i]=x[i*m+(s[i]=='+'?j:m-1-j)];k.push_back(id[e]);}for(int q:k)inc[q].push_back(K.size());K.push_back(k);}
 long bd=C(n-1,r-1)-C(n-1-d,r-1),ex=C(n,r)-C(n-d,r);int bad=0,opt=0,badopt=0;map<int,int>which;
 for(int t=0;t<T;t++){vector<int>o(nE);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),rng);
  if(t%3){vector<double>vw(n),w(nE);for(auto&x:vw)x=(rng()%1000)/1000.;vector<vector<double>>pw(n,vector<double>(n));for(auto&a:pw)for(auto&b:a)b=(rng()%1000)/1000.;for(int i=0;i<nE;i++){double a=0;for(int x:E[i])for(int y:E[i])a+=(t%3==1?vw[x]:pw[x][y]);w[i]=a;}sort(o.begin(),o.end(),[&](int a,int b){return w[a]<w[b];});}
  vector<char>cnt(K.size(),0),in(nE,0);int g=0;
  for(int e:o){bool ok=1;for(int k:inc[e])if(cnt[k]==m-1){ok=0;break;}if(ok){in[e]=1;g++;for(int k:inc[e])cnt[k]++;}}
  long best=1e9;int bv=0;vector<long>all;for(int u=0;u+1<n;u++){long h=0;for(int i=0;i<nE;i++)if(in[i]){auto e=E[i];bool a=count(e.begin(),e.end(),u),b=count(e.begin(),e.end(),u+1);if(a&&b)h++;else if(a){for(int&x:e)if(x==u)x=u+1;if(in[id[e]])h++;}}all.push_back(h);if(h<best)best=h,bv=u;}
  bool B=best>bd;bad+=B;if(g==ex){opt++;badopt+=B;}if(!B)for(int u=0;u+1<n;u++)if(all[u]<=bd)which[u]++;
  if(B&&bad<=2){printf(" ex g=%d bd=%ld:",g,bd);for(long h:all)printf(" %ld",h);puts("");}
 }
 printf("r%d m%d n%d %s bad %d/%d opt %d badopt %d good v:",r,m,n,s.c_str(),bad,T,opt,badopt);for(auto&x:which)printf(" %d:%d",x.first,x.second);puts("");}
