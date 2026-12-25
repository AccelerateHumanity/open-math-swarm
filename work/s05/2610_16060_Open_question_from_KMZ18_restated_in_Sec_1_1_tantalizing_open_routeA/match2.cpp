// as match.cpp but reachable-state evaluation by layered hashing-free recursion with version stamps; seeds from m-1 graph on argv
#include <bits/stdc++.h>
using namespace std; int m; vector<int> adj; vector<float> memo; vector<unsigned char> st; unsigned char ver=0;
float go(int A,int B){ if(A==(1<<m)-1) return 0; size_t ix=(size_t)A<<m|B; if(st[ix]==ver) return memo[ix]; double t=0;int k=0;
 for(int i=0;i<m;i++) if(!(A>>i&1)){k++; int c=adj[i]&~B; if(!c){t+=go(A|1<<i,B);continue;} double b=1e9; for(int d=c;d;d&=d-1){int x=d&-d; b=min(b,1.0+go(A|1<<i,B|x));} t+=b;} st[ix]=ver;return memo[ix]=t/k;}
double ev(){if(++ver==0){fill(st.begin(),st.end(),0);ver=1;}return go(0,0)/m;}
int main(int c,char**v){m=atoi(v[1]);double T=atof(v[2]);mt19937 g(atoi(v[3]));memo.resize((size_t)1<<2*m);st.assign((size_t)1<<2*m,0);
 vector<int> s0;for(int i=4;i<c;i++)s0.push_back(atoi(v[i])); double G=9;
 auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 while(el()<T){ adj=s0; while((int)adj.size()<m){ // insert a clone of a random vertex, linked to it one or both ways
    int k=adj.size(),q=g()%k,w=g()%4; int row=adj[q]; for(int i=0;i<k;i++) if(adj[i]>>q&1) if(i!=q||w&1) adj[i]|=1<<k; adj.push_back(row|1<<k); if(!(w&2)) adj[k]&=~(1<<q); }
  double cur=ev();int f=0;while(f<2*m*m&&el()<T){auto s=adj;int q=1+g()%3;while(q--){int i=g()%m,j=g()%m;if(i!=j)adj[i]^=1<<j;}double w=ev();if(w<=cur+1e-7){if(w<cur-1e-7)f=0;else f++;cur=w;}else{adj=s;f++;}
   if(cur<G-1e-7){G=cur;printf("%d %.6f :",m,G);for(int x:adj)printf(" %d",x);puts("");fflush(stdout);}}}}
