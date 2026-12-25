// adaptive-adversarial tie-breaks, unweighted matching: DP over (arrived A, taken agents B). hill climb over graphs containing the diagonal
#include <bits/stdc++.h>
using namespace std; int m; vector<int> adj; vector<float> memo;
float go(int A,int B){ if(A==(1<<m)-1) return 0; float&r=memo[(size_t)A<<m|B]; if(r>=0) return r; double t=0;int k=0;
 for(int i=0;i<m;i++) if(!(A>>i&1)){k++; int c=adj[i]&~B; if(!c){t+=go(A|1<<i,B);continue;} double b=1e9; for(int d=c;d;d&=d-1){int x=d&-d; b=min(b,1.0+go(A|1<<i,B|x));} t+=b;} return r=t/k;}
double ev(){fill(memo.begin(),memo.end(),-1.f);return go(0,0)/m;}
int main(int c,char**v){m=atoi(v[1]);double T=atof(v[2]);mt19937 g(atoi(v[3]));memo.resize((size_t)1<<2*m);adj.resize(m);
 for(int i=0;i<m;i++) adj[i]=((1<<m)-1)&~((1<<i)-1); double G=ev(); printf("triangular %d %.6f  iid %.6f\n",m,G,1-pow(1-1.0/m,m));fflush(stdout);
 auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; int run=0;
 while(el()<T){ if(run++){int p=g()%4+1;for(int i=0;i<m;i++){adj[i]=1<<i;for(int j=0;j<m;j++) if((int)(g()%6)<p&&(j>i||g()%3==0)) adj[i]|=1<<j;}}
  double cur=ev();int f=0;while(f<3*m*m&&el()<T){auto s=adj;int q=1+g()%3;while(q--){int i=g()%m,j=g()%m;if(i!=j)adj[i]^=1<<j;}double w=ev();if(w<=cur+1e-7){if(w<cur-1e-7)f=0;else f++;cur=w;}else{adj=s;f++;}
   if(cur<G-1e-7){G=cur;printf("%d %.6f :",m,G);for(int x:adj)printf(" %d",x);puts("");fflush(stdout);}}}
 printf("runs %d\n",run);}
