// Random search: coefficients of pi_{w0J} pibar_b pi_v in 0-Hecke algebra of S_n, n<=16.
// x stored as inverse one-line word (nibbles); s*x swaps entries s,s+1 if ascending.
// usage: rnd n seconds seed cap mode    mode 0: v=w0K, 1: random v, 2: v of forest type
#include <bits/stdc++.h>
#include <x86intrin.h>
using namespace std; typedef uint64_t U; int n; mt19937_64 R;
inline int g(U x,int i){return x>>(4*i)&15;}
inline U sw(U x,int s){U a=g(x,s)^g(x,s+1);return x^(a<<(4*s))^(a<<(4*s+4));}
int rn(int k){return R()%k;}
U pack(vector<int>&p){U x=0;for(int i=0;i<n;i++)x|=(U)p[i]<<(4*i);return x;}
// v inverse word q: v^{-1}(i)=q[i].
vector<int> randv(int mode){vector<int>q(n);iota(q.begin(),q.end(),0);
 if(mode==1){ // partial random
  int k=rn(n*(n-1)/2+1);while(k--){int s=rn(n-1);if(q[s]<q[s+1])swap(q[s],q[s+1]);}return q;}
 // forest: anc interval [a_j,j]; inversions of v at position pairs (i,j), i in [a_j,j)
 vector<int>a(n);
 if(mode==0){int st=0;for(int j=0;j<n;j++){if(j&&rn(3)==0)st=j;a[j]=st;}}
 else for(int j=0;j<n;j++){a[j]=j;while(a[j]>0&&rn(5)<3)a[j]=a[a[j]-1];}
 // d=wv..., Q={w: w(i)<w(j) for i in [a_j,j)}: v has v^{-1}(i)>v^{-1}(j) exactly for these pairs
 for(int i=0;i<n;i++){int r=0;for(int j=0;j<n;j++)if(j!=i){int lo=min(i,j),hi=max(i,j);bool inv=lo>=a[hi];bool before=(j<i)!=inv; if(before)r++;}q[i]=r;}
 return q;}
int main(int c,char**A){n=atoi(A[1]);double T=atof(A[2]);R.seed(atoi(A[3]));size_t cap=atol(A[4]);int mode=atoi(A[5]);
 time_t t0=time(0);long tests=0,nzc=0;vector<pair<U,int>>V,W;map<int,long>hist;long mx=0,maxfib=0;
 while(time(0)-t0<T){auto q=randv(mode);U v=pack(q);V.assign(1,{v,1});
  vector<int> bi(n);iota(bi.begin(),bi.end(),0); // b^{-1}
  vector<int> word;int fail=0;
  while(V.size()<=cap&&fail<4*n){int s=rn(n-1);if(bi[s]>bi[s+1]){fail++;continue;}
   size_t k=0;for(auto&x:V)k+=g(x.first,s)<g(x.first,s+1);
   if(!k){fail++;continue;}
   W.clear();for(auto&x:V)if(g(x.first,s)<g(x.first,s+1)){W.push_back(x);W.push_back({sw(x.first,s),-x.second});}
   V.swap(W);swap(bi[s],bi[s+1]);word.push_back(s);fail=0;mx=max<long>(mx,V.size());
   int free_=0;for(int i=0;i<n-1;i++)if(bi[i]<bi[i+1])free_|=1<<i;
   int trials=V.size()<2000?6:2;set<int>done;
   for(int t=0;t<trials;t++){int J=free_; if(t)J&=(int)(R()|(t&1?R():0)); if(!J||!done.insert(J).second)continue;
    W=V;for(auto&x:W){int st=0;U y=0;while(st<n){int en=st;while(en<n-1&&(J>>en&1))en++;int m=0;for(int i=st;i<=en;i++)m|=1<<g(x.first,i);
       for(int i=st;i<=en;i++){int h=31-__builtin_clz(m);m^=1<<h;y|=(U)h<<(4*i);}st=en+1;}x.first=y;}
    sort(W.begin(),W.end(),[](auto&a,auto&b){return a.first<b.first;});
    tests++;for(size_t i=0;i<W.size();){size_t j=i;int z=0;while(j<W.size()&&W[j].first==W[i].first)z+=W[j++].second;maxfib=max<long>(maxfib,j-i);
     hist[z]++;if(abs(z)>1){printf("FOUND n=%d mode=%d coef %d\n vinv:",n,mode,z);for(int w:q)printf(" %d",w);printf("\n b word (rightmost letter first):");for(int w:word)printf(" %d",w);printf("\n J:");for(int w=0;w<n-1;w++)if(J>>w&1)printf(" %d",w);printf("\n yinv:");for(int w=0;w<n;w++)printf(" %d",g(W[i].first,w));puts("");return 0;}
     i=j;}}
  }}
 printf("n=%d mode=%d tests %ld maxsupport %ld maxfibre %ld:",n,mode,tests,mx,maxfib);for(auto&[k,z]:hist)printf(" [%d]=%ld",k,z);puts("");}
