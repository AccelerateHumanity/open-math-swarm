// stdin: gentreeg -p n output. pass: fingerprint det(x I + L) mod p with p=2^61-1, group collisions, test F2
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef __uint128_t u128;
const u64 P=(1ULL<<61)-1;
u64 mul(u64 a,u64 b){u128 t=(u128)a*b;u64 r=(u64)(t&P)+(u64)(t>>61);return r>=P?r-P:r;}
u64 pw(u64 a,u64 e){u64 r=1;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}
const u64 X=1234567890123456789ULL%P;
const u64 Q=2147483647ULL;
u64 qpw(u64 a,u64 e){u64 r=1;for(;e;e>>=1,a=a*a%Q)if(e&1)r=r*a%Q;return r;}
int n;
u64 fp(const signed char*p){ // parent p[v]<v ; homogeneous num/den recursion
  u64 num[40],den[40]; // value a_v=num/den, after processing children: a_v = x+deg - sum 1/a_c. Track D_v=prod: f=det subtree, g=det subtree minus root
  u64 A[40],g[40],S[40]; int deg[40]={0};
  for(int v=1;v<n;v++){deg[v]++;deg[p[v]]++;}
  // prodF[v]=prod f(c), T[v]=sum_c g(c) prod_{others} f
  for(int v=0;v<n;v++){g[v]=1;S[v]=0;}
  for(int v=n-1;v>=0;v--){ u64 f=mul((X+deg[v])%P,g[v]); f=(f+P-S[v])%P; if(!v) return f; int q=p[v]; S[q]=(mul(S[q],f)+mul(g[q],g[v]))%P; g[q]=mul(g[q],f);} return 0;}
u64 f2(const signed char*p,u64 x){ vector<vector<int>> adj(n); for(int v=1;v<n;v++){adj[v].push_back(p[v]);adj[p[v]].push_back(v);}
  int N=n*(n-1)/2; vector<vector<int>> id(n,vector<int>(n)); int k=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)id[i][j]=id[j][i]=k++;
  vector<vector<u64>> M(N,vector<u64>(N,0));
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){int a=id[i][j]; u64 d=0; for(int t:adj[i])if(t!=j){d++;M[a][id[t][j]]=Q-1;} for(int t:adj[j])if(t!=i){d++;M[a][id[i][t]]=Q-1;} M[a][a]=(x+d)%Q;}
  u64 det=1; for(int c=N-1;c>=0;c--){int r=c;while(r>=0&&!M[r][c])r--; if(r<0)return 0; if(r!=c){swap(M[r],M[c]);det=Q-det;} det=det*M[c][c]%Q; u64 iv=qpw(M[c][c],Q-2);
    for(int i=0;i<c;i++)if(M[i][c]){u64 f=(Q-M[i][c]*iv%Q)%Q; for(int j=0;j<c;j++)if(M[c][j])M[i][j]=(M[i][j]+f*M[c][j])%Q;}} return det;}
int main(int c,char**v){n=atoi(v[1]); vector<signed char> T; vector<pair<u64,unsigned>> K; char buf[512]; signed char p[40];
  while(fgets(buf,512,stdin)){char*s=buf;int k=0;long t;char*e; while(t=strtol(s,&e,10),e!=s){p[k++]=t-1;s=e;} if(k!=n){fprintf(stderr,"bad line %s",buf);return 1;} K.push_back({fp(p),(unsigned)K.size()}); T.insert(T.end(),p,p+n);}
  sort(K.begin(),K.end()); size_t cl=0,tr=0,dets=0,un=0;
  for(size_t i=0;i<K.size();){size_t j=i;while(j<K.size()&&K[j].first==K[i].first)j++; if(j-i>1){cl++;tr+=j-i; map<array<long,2>,vector<unsigned>> m;
     for(size_t k=i;k<j;k++){const signed char*q=&T[(size_t)K[k].second*n]; long deg[40]={0};for(int a=1;a<n;a++){deg[a]++;deg[q[a]]++;} long r=0; for(int a=1;a<n;a++)r+=(deg[a]-1)*(deg[q[a]]-1);
        // paths of length 4: sum over center pairs
        long s2=0; long sm[40]={0},sq[40]={0}; for(int a=1;a<n;a++){long x=deg[a]-1,y=deg[q[a]]-1; sm[a]+=y;sq[a]+=y*y;sm[q[a]]+=x;sq[q[a]]+=x*x;} (void)s2;
        m[{r,0}].push_back(K[k].second);}
     for(auto&g:m)if(g.second.size()>1){map<u64,vector<unsigned>> h; for(unsigned t:g.second){dets++;h[f2(&T[(size_t)t*n],987654321)].push_back(t);} 
       for(auto&x:h)if(x.second.size()>1){ map<u64,vector<unsigned>> h2; for(unsigned t:x.second)h2[f2(&T[(size_t)t*n],192837465)].push_back(t); for(auto&y:h2)if(y.second.size()>1){un++;printf("UNRESOLVED n=%d\n",n);for(unsigned t:y.second){for(int a=0;a<n;a++)printf("%d ",T[(size_t)t*n+a]+1);puts("");}fflush(stdout);}}}
  } i=j;}
  printf("n=%d trees=%zu classes=%zu trees_in=%zu dets=%zu unresolved=%zu\n",n,K.size(),cl,tr,dets,un);}
