// bidirectional search for a derivation, in Gamma(A_8), that c(1,2,3)=c(2,3,1)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u;
int N; vector<array<int,4>> D; map<vector<int>,int> id; // perm->index
vector<vector<int>> P; vector<vector<vector<int>>> two; vector<vector<array<int,2>>> split1;
int main(int c,char**v){N=atoi(v[1]);int L=atoi(v[2]);size_t cap=atoll(v[3]);
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int d=a+1;d<N;d++)for(int e=d+1;e<N;e++)if(d!=b&&e!=b){vector<int>p(N);iota(p.begin(),p.end(),0);swap(p[a],p[b]);swap(p[d],p[e]);if(!id.count(p)){id[p]=D.size();D.push_back({a,b,d,e});P.push_back(p);}}
 int n=D.size();printf("%d gens\n",n);
 auto mul=[&](const vector<int>&x,const vector<int>&y){vector<int>z(N);for(int i=0;i<N;i++)z[i]=x[y[i]];return z;};
 // merge[x][y], swap
 vector<vector<int>> mg(n,vector<int>(n,-1)),co(n,vector<int>(n,0)); split1.resize(n);
 for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y){auto z=mul(P[x],P[y]);if(z==mul(P[y],P[x])){co[x][y]=1;auto it=id.find(z);if(it!=id.end()){mg[x][y]=it->second;split1[it->second].push_back({x,y});}}}
 // aux change: groups of pairs D(ab|ij)D(ab|jk)
 auto dd=[&](int a,int b,int i,int j){vector<int>p(N);iota(p.begin(),p.end(),0);swap(p[a],p[b]);swap(p[i],p[j]);return id[p];};
 vector<vector<vector<array<int,2>>>> ax(n,vector<vector<array<int,2>>>(n));
 for(int i=0;i<N;i++)for(int j=0;j<N;j++)for(int k=0;k<N;k++)if(i!=j&&j!=k&&i!=k){vector<array<int,2>>g;for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)if(a!=i&&a!=j&&a!=k&&b!=i&&b!=j&&b!=k)g.push_back({dd(a,b,i,j),dd(a,b,j,k)});if(N>=8)for(auto&x:g)ax[x[0]][x[1]]=g;}
 typedef basic_string<unsigned char> S; 
 auto nb=[&](const S&w,auto f){int l=w.size();for(int i=0;i<l;i++){
   if(l<L)for(auto&q:split1[w[i]]){S z=w.substr(0,i);z+=(unsigned char)q[0];z+=(unsigned char)q[1];z+=w.substr(i+1);f(z);}
   if(i+1<l){int x=w[i],y=w[i+1];if(x==y){f(w.substr(0,i)+w.substr(i+2));continue;}
    if(co[x][y]){S z=w;swap(z[i],z[i+1]);f(z);}
    if(mg[x][y]>=0){S z=w.substr(0,i);z+=(unsigned char)mg[x][y];z+=w.substr(i+2);f(z);}
    for(auto&q:ax[x][y]){S z=w;z[i]=q[0];z[i+1]=q[1];f(z);}}}};
 S a,b;a+=(unsigned char)dd(3,4,0,1);a+=(unsigned char)dd(3,4,1,2);b+=(unsigned char)dd(3,4,1,2);b+=(unsigned char)dd(3,4,2,0);
 struct H{size_t operator()(const S&s)const{u h=1469598103934665603ULL;for(auto c:s){h^=c;h*=1099511628211ULL;}return h^(h>>29);}};
 unordered_map<S,S,H>A,B;A[a]=a;B[b]=b;vector<S>fa{a},fb{b};
 auto pr=[&](const S&w){for(auto x:w)printf(" (%d%d|%d%d)",D[x][0]+1,D[x][1]+1,D[x][2]+1,D[x][3]+1);puts("");};
 while(fa.size()&&fb.size()&&A.size()+B.size()<cap){bool f=fa.size()<=fb.size();auto&F=f?fa:fb;auto&M=f?A:B;auto&O=f?B:A;vector<S>nx;S hit;bool ok=false;
  for(auto&w:F){nb(w,[&](const S&z){if(!ok&&M.emplace(z,w).second){nx.push_back(z);if(O.count(z)){ok=true;hit=z;}}});if(ok||M.size()>cap)break;}
  if(ok){vector<S>p{hit};while(A[p.back()]!=p.back())p.push_back(A[p.back()]);reverse(p.begin(),p.end());S q=hit;while(B[q]!=q){q=B[q];p.push_back(q);}printf("found L=%d steps %zu\n",L,p.size()-1);for(auto&w:p)pr(w);return 0;}
  F=nx;fprintf(stderr,"%zu %zu\n",A.size(),B.size());}
 printf("fail N=%d L=%d %zu %zu\n",N,L,A.size(),B.size());}
