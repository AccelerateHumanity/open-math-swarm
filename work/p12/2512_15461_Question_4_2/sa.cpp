// simulated annealing for ex_<(n,{Nest,Cross,Sep}-M_k)
#include <bits/stdc++.h>
using namespace std; int n,k; bool g[40][40]; typedef vector<pair<int,int>> V; mt19937_64 R;
int f[42][42];
bool viol(V&m){ m.clear();
 // nested
 for(int d=0;d<n;d++)for(int l=1;l+d<=n;l++){int r=l+d; if(d==0){f[l][r]=0;continue;}
  int b=max(f[l+1][r],f[l][r-1]); if(g[l][r])b=max(b,(d>=2?f[l+1][r-1]:0)+1); f[l][r]=b;}
 if(f[1][n]>=k){int l=1,r=n;while(l<r&&(int)m.size()<k){ if(f[l+1][r]==f[l][r])l++; else if(f[l][r-1]==f[l][r])r--; else {m.push_back({l,r});l++;r--;}} return true;}
 {int last=0;V t; for(int r=1;r<=n;r++)for(int l=r-1;l>last;l--)if(g[l][r]){t.push_back({l,r});last=r;break;} if((int)t.size()>=k){m=t;m.resize(k);return true;}}
 for(int s=k;s<=n-k;s++){ for(int i=0;i<=s;i++)f[i][s]=0; for(int j=s;j<=n;j++)f[0][j]=0;
  for(int i=1;i<=s;i++)for(int j=s+1;j<=n;j++)f[i][j]=max(max(f[i-1][j],f[i][j-1]),f[i-1][j-1]+(int)g[i][j]);
  if(f[s][n]>=k){int i=s,j=n; while((int)m.size()<k){ if(f[i-1][j]==f[i][j])i--; else if(f[i][j-1]==f[i][j])j--; else {m.push_back({i,j});i--;j--;}} return true;}}
 return false;}
int main(int c,char**v){n=atoi(v[1]);k=atoi(v[2]);double secs=atof(v[3]);R.seed(atoi(v[4])); int show=c>5?atoi(v[5]):1;
 int e=0,best=0; bool bg[40][40]; map<string,int> seen; V m; auto t0=chrono::steady_clock::now(); uniform_real_distribution<double>U(0,1);
 double T=1; long it=0; double cyc=4.0; int cb=0; set<string> opt;
 while(1){ if(it++%256==0){double t=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); if(t>secs)break; double p=fmod(t,cyc)/cyc; T=1.0*pow(0.12,p);}
  int a=R()%n+1,b=R()%n+1; if(a==b)continue; if(a>b)swap(a,b); if(g[a][b])continue;
  g[a][b]=1; V rem; int lim=1+(-log(U(R)+1e-12))*T; bool ok=true;
  while(viol(m)){ if((int)rem.size()>=lim){ok=false;break;} pair<int,int>x; do x=m[R()%m.size()]; while(x==make_pair(a,b)); g[x.first][x.second]=0; rem.push_back(x);}
  if(!ok){g[a][b]=0; for(auto x:rem)g[x.first][x.second]=1; continue;}
  e+=1-(int)rem.size(); if(e>best){best=e;opt.clear();}
  if(e==best&&opt.size()<2000){string s; for(int i=1;i<=n;i++)for(int j=i+1;j<=n;j++)s+=g[i][j]?'1':'.'; opt.insert(s);} }
 printf("n=%d k=%d best=%d excess=%d nopt=%zu\n",n,k,best,best-(k-1)*n,opt.size());
 int q=0; for(auto&s:opt){ if(q++>=show)break; int p=0; for(int i=1;i<=n;i++){ for(int j=1;j<=i;j++)putchar(' '); for(int j=i+1;j<=n;j++)putchar(s[p++]); puts("");} puts("--");}
}
