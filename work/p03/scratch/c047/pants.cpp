// exchange graph of the pants quiver (sphere, 3 boundary comps, 1 marked pt each): distances d(T0,T0[k])
#include <bits/stdc++.h>
using namespace std; const int n=6; typedef array<int,n*n> M; 
struct S{M B,G,C;};
int B0[6][6]={{0,1,-1,-1,0,0},{-1,0,1,0,-1,0},{1,-1,0,0,0,-1},{1,0,0,0,-1,1},{0,1,0,1,0,-1},{0,0,1,-1,1,0}};
S mut(const S&s,int k){S r=s;int e=0;for(int i=0;i<n;i++)if(s.C[i*n+k]){int g=s.C[i*n+k]>0?1:-1;if(e&&e!=g){puts("sign");exit(1);}e=g;}
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){if(i==k||j==k)r.B[i*n+j]=-s.B[i*n+j];else{int a=s.B[i*n+k],b=s.B[k*n+j];r.B[i*n+j]=s.B[i*n+j]+(a>0&&b>0?a*b:(a<0&&b<0?-a*b:0));}
  if(j==k)r.C[i*n+j]=-s.C[i*n+j];else r.C[i*n+j]=s.C[i*n+j]+max(0,e*s.B[k*n+j])*s.C[i*n+k];}
 for(int i=0;i<n;i++){int v=-s.G[i*n+k];for(int j=0;j<n;j++)v+=max(0,-e*s.B[j*n+k])*s.G[i*n+j];r.G[i*n+k]=v;}
 return r;}
typedef vector<array<short,6>> K;
K key(const S&s){K v(n);for(int j=0;j<n;j++)for(int i=0;i<n;i++)v[j][i]=s.G[i*n+j];sort(v.begin(),v.end());return v;}
struct H{size_t operator()(const K&k)const{size_t h=1;for(auto&a:k)for(short x:a)h=h*1000003+x+77;return h;}};
S st;
vector<int> green(const S&s0,int lim){ // shortest max green sequence
 vector<int>path;S s=s0;function<bool(S,int)>f=[&](S s,int d){vector<int>g;for(int k=0;k<n;k++){for(int i=0;i<n;i++)if(s.C[i*n+k]>0){g.push_back(k);break;}}
  if(g.empty())return true;if((int)g.size()>0&&d==0)return false;for(int k:g){path.push_back(k);if(f(mut(s,k),d-1))return true;path.pop_back();}return false;};
 for(int d=1;d<=lim;d++){path.clear();if(f(s0,d))return path;}return {};}
int main(int c,char**v){int R=atoi(v[1]);for(int i=0;i<36;i++){st.B[i]=B0[i/6][i%6];st.G[i]=st.C[i]=(i/6==i%6);}
 auto p=green(st,14);printf("shortest maximal green length %zu:",p.size());for(int x:p)printf(" %d",x+1);puts("");
 // apply p; find permutation, iterate for T[k]
 S s=st;vector<S>T={st};
 for(int k=1;k<=4;k++){ // MGS from T[k-1] : same path up to permutation. find perm by matching C of shift: recompute with fresh framing
  S f=s;for(int i=0;i<36;i++)f.C[i]=(i/6==i%6);auto q=green(f,14);for(int x:q)s=mut(s,x);T.push_back(s);printf("T[%d] via %zu; seq",k,q.size());for(int x:q)printf(" %d",x+1);puts("");}
 auto ball=[&](S a,int r){unordered_map<K,int,H>D;D[key(a)]=0;vector<S>q={a};for(int d=1;d<=r;d++){vector<S>nq;for(auto&x:q)for(int k=0;k<n;k++){S y=mut(x,k);if(D.emplace(key(y),d).second)nq.push_back(y);}q.swap(nq);printf("  r%d %zu\n",d,q.size());fflush(stdout);}return D;};
 auto D0=ball(T[0],R);
 for(int k=1;k<=4;k++){auto Dk=ball(T[k],R);int best=999;for(auto&z:Dk){auto it=D0.find(z.first);if(it!=D0.end())best=min(best,it->second+z.second);}printf("d(T0,T0[%d]) = %d%s\n",k,best,best==999?" (more than 2R)":"");fflush(stdout);}
}
