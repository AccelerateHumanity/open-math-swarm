#include <bits/stdc++.h>
using namespace std; typedef unsigned U;
int n; U a[16]; vector<char> bip,con; 
bool conn(U s){U r=s&-s,f=r;while(f){int i=__builtin_ctz(f);f&=f-1;U k=a[i]&s&~r;r|=k;f|=k;}return r==s;}
bool bipar(U s){U A=0,B=0,left=s;while(left){U r=left&-left;U L=r;A|=r;left&=~r;int side=0;while(L){U N=0,t=L;while(t){int i=__builtin_ctz(t);t&=t-1;N|=a[i]&s;}U&same=side?B:A;U&oth=side?A:B;if(N&same)return false;L=N&~oth;oth|=L;left&=~L;side^=1;}}return true;}
U nbr(U s){U r=s;while(s){int i=__builtin_ctz(s);s&=s-1;r|=a[i];}return r;}
long cnt=0,tightc=0,eq=0,uf=0,greedyc=0; int minsl=99;
void test(bool greedy){U full=(1u<<n)-1;if(!conn(full))return;cnt++;int b=0,g=99;
 for(U s=1;s<=full;s++){int p=__builtin_popcount(s);if(p>b&&bipar(s))b=p;if(p<g&&nbr(s)==full&&conn(s))g=p;}
 int D=0,R=99;vector<array<int,16>>d(n);
 for(int i=0;i<n;i++){U s=1u<<i;int k=0;d[i].fill(0);while(s!=full){U t=nbr(s);k++;for(int j=0;j<n;j++)if((t&~s)>>j&1)d[i][j]=k;s=t;}int c=0,e=0;for(int j=0;j<n;j++){if(j!=i&&d[i][j]<=2)c++;e=max(e,(d[i][j]+1)/2);}D=max(D,c);R=min(R,e);}
 int L=n==2?2:n-g,sl=L+b-D-2*R;minsl=min(minsl,sl);if(!sl)eq++;
 if(sl<0||b<g+1){printf("FAIL ineq n=%d\n",n);exit(1);}
 if(b==g+1){tightc++;
  for(int x=0;x<n;x++)for(int p=0;p<n;p++)if(a[x]>>p&1)for(int q=0;q<p;q++)if((a[x]>>q&1)&&!(a[p]>>q&1)){if(a[x]&~(a[p]|a[q])&~(1u<<p|1u<<q)){puts("FAIL claw");exit(1);}}
  for(int v=0;v<n;v++){int c[16]={0},m=0;for(int j=0;j<n;j++){c[d[v][j]]++;m=max(m,d[v][j]);}bool ok=m>=3;for(int k=3;k<=m;k++)ok&=c[k]==1;if(ok){if(m%2){puts("FAIL far");exit(1);}uf++;}}}
 if(greedy){for(U X=1;X<=full;X++)if(conn(X)){U N=nbr(X);for(U W=N;W;W=(W-1)&N){int k=__builtin_popcount(W)-__builtin_popcount(X);if(k<=b-g||!bipar(W))continue;
   // conclusion fails: every r0 must have an outside vertex adjacent to W\{r0}
   U t=full&~N;U S=0;while(t){int i=__builtin_ctz(t);t&=t-1;S|=a[i]&W;}
   greedyc++; if(__builtin_popcount(S)<2){puts("FAIL greedy");exit(1);}}}}
}
int main(){for(n=2;n<=6;n++){int m=n*(n-1)/2;for(U g=0;g<(1u<<m);g++){int k=0;memset(a,0,sizeof a);for(int i=0;i<n;i++)for(int j=0;j<i;j++,k++)if(g>>k&1)a[i]|=1u<<j,a[j]|=1u<<i;test(n<=5||g%7==0);}printf("n=%d all labelled conn=%ld tight=%ld eq=%ld minslack=%d greedy cases=%ld\n",n,cnt,tightc,eq,minsl,greedyc);fflush(stdout);}
 n=7;for(U g=0;g<(1u<<21);g++){int k=0;memset(a,0,sizeof a);for(int i=0;i<n;i++)for(int j=0;j<i;j++,k++)if(g>>k&1)a[i]|=1u<<j,a[j]|=1u<<i;test(g%997==0);}printf("n=7 cum conn=%ld tight=%ld eq=%ld minslack=%d greedy=%ld\n",cnt,tightc,eq,minsl,greedyc);fflush(stdout);
 mt19937 r(1);auto t0=time(0);for(long it=0;time(0)-t0<240;it++){n=8+r()%5;memset(a,0,sizeof a);
  // random tree-like/path/cycle backbone plus random edges or line graphs
  int ty=r()%3;auto ad=[&](int i,int j){if(i!=j)a[i]|=1u<<j,a[j]|=1u<<i;};
  if(ty==0){for(int i=1;i<n;i++)ad(i,r()%i);int x=r()%(2*n);while(x--)ad(r()%n,r()%n);}
  else if(ty==1){int c=5+r()%(n-5);for(int i=0;i<c;i++)ad(i,(i+1)%c);for(int i=c;i<n;i++){int s=r()%c,l=1+r()%4;for(int q=0;q<l;q++)ad(i,(s+q)%c);if(r()%2){s=r()%c;ad(i,s);ad(i,(s+1)%c);}for(int j=c;j<i;j++)if(r()%2)ad(i,j);}}
  else{int c=4+r()%5;vector<pair<int,int>>e;for(int t=0;t<n;t++){int x=r()%c,y=r()%c;while(x==y)y=r()%c;e.push_back({x,y});}for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(e[i].first==e[j].first||e[i].first==e[j].second||e[i].second==e[j].first||e[i].second==e[j].second)ad(i,j);}
  test(0);}
 printf("with random n=8..12: conn=%ld tight=%ld eq=%ld minslack=%d tight&unique-tail(even ecc)=%ld\nALL OK\n",cnt,tightc,eq,minsl,uf);}
