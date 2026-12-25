// mode J: I(w) subset pbr(J(w)), J by brute-force definition. mode P: all distinct C=I(u)|I(v), pbr(C)==I(u v v).
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u;typedef vector<signed char> P;
int n,N,M;vector<u> I;vector<int>L;vector<vector<int>> rm,lm;
u pbr(u C,u want){u out=0;static vector<int> seen;static int st=0;seen.resize(M,0);
 for(int b=0;b<N;b++)if(want>>b&1){st++;vector<int>Q{0};seen[0]=st;bool ok=false;
  for(size_t k=0;k<Q.size()&&!ok;k++){int x=Q[k],y=lm[x][b]; // y=s_b x
   for(int a=0;a<N&&!ok;a++)if(C>>a&1){int z=rm[x][a];if(L[z]<=L[x])continue;
    if(z==y){ok=true;break;}               // x t_a x^-1 = s_b ; middle letter
    if(L[rm[y][a]]>=L[y])continue;         // mirrored letter must also increase: s_b x t_a -> s_b x
    if(seen[z]!=st){seen[z]=st;Q.push_back(z);}}}
  if(ok)out|=1ull<<b;}return out;}
int main(int c,char**v){cin>>n>>N;vector<P>t(N,P(N));for(auto&p:t)for(auto&x:p){int y;cin>>y;x=y;}
 auto comp=[&](const P&p,const P&q){P r(N);for(int i=0;i<N;i++)r[i]=q[i]>0?p[q[i]-1]:-p[-q[i]-1];return r;};
 P e(N);iota(e.begin(),e.end(),1);map<P,int>id{{e,0}};vector<P>W{e};
 for(size_t q=0;q<W.size();q++)for(int i=0;i<n;i++){P x=comp(W[q],t[i]);if(id.emplace(x,W.size()).second)W.push_back(x);}
 M=W.size();I.assign(M,0);L.assign(M,0);rm.assign(M,vector<int>(N));lm=rm;
 for(int w=0;w<M;w++){for(int r=0;r<N;r++){if(W[w][r]<0){I[w]|=1ull<<(-W[w][r]-1);L[w]++;}rm[w][r]=id.at(comp(W[w],t[r]));lm[w][r]=id.at(comp(t[r],W[w]));}}
 for(int w=1;w<M;w++)assert(L[w]>=L[w-1]);
 u full=N==64?~0ull:(1ull<<N)-1;long tot=0,bad=0,tr=0;
 if(v[1][0]=='J'){for(int w=0;w<M;w++){vector<u>U(N,0);vector<int>last(N,0);
   for(int h=0;h<=w;h++)if(!(I[h]&~I[w]))for(u x=I[w]&~I[h];x;x&=x-1){int a=__builtin_ctzll(x);U[a]|=I[h];last[a]=h;}
   u J=0;for(int a=0;a<N;a++)if(I[w]>>a&1&&U[a]==I[last[a]])J|=1ull<<a;
   u g=pbr(J,I[w]);tot+=L[w];tr+=__builtin_popcountll(J);bad+=__builtin_popcountll(I[w]&~g);}
  printf("J: N=%d W=%d pairs=%ld inJ=%ld failures=%ld\n",N,M,tot,tr,bad);}
 else{long lim=c>2?atol(v[2]):-1;mt19937_64 rg(1);set<u>S;
  if(lim<0)for(int x=0;x<M;x++)for(int y=0;y<=x;y++)S.insert(I[x]|I[y]);else while((long)S.size()<lim)S.insert(I[rg()%M]|I[rg()%M]);
  for(u C:S){int j=0;while(C&~I[j])j++;u g=pbr(C,full);tot++;if(g!=I[j])bad++;if(g!=C)tr++;}
  printf("P: N=%d W=%d sets=%ld nontrivial=%ld failures(pbr!=I(join))=%ld\n",N,M,tot,tr,bad);}
}
