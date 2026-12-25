// search for small non-ample connected (=peak-pit) maximal Condorcet domains containing the identity
// state: one peak-pit window per triple; D = all orders obeying them; cost = |D| + lam*#(orders addable to D)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; typedef vector<U> B; typedef vector<int> V;
int n; size_t N,W; vector<V> P; vector<array<int,3>> T;
int pat(int pa,int pb,int pc){ if(pa<pb&&pb<pc)return 0; if(pa<pc&&pc<pb)return 1; if(pc<pa&&pa<pb)return 2; if(pc<pb&&pb<pa)return 3; if(pb<pc&&pc<pa)return 4; return 5;}
int allowed[64],R4[4]; vector<B> bp; // bp[t*6+pattern]
vector<B> bw; // t*4+window
vector<B> ba; // t*64+mask : orders p with mask|pat condorcet
B rev[100];
int main(int c,char**v){ n=atoi(v[1]); double secs=atof(v[2]); mt19937 g(atoi(v[3])); double lam=c>4?atof(v[4]):1; int target=c>5?atoi(v[5]):0;
  for(int r=0;r<4;r++){int m=0;for(int j=0;j<4;j++)m|=1<<((6-r+j)%6);R4[r]=m;}
  for(int m=0;m<64;m++){allowed[m]=0;int miss[9][2]={{0,1},{1,2},{2,3},{3,4},{4,5},{5,0},{0,3},{1,4},{2,5}}; for(auto&q:miss)if(!(m>>q[0]&1)&&!(m>>q[1]&1))allowed[m]=1;}
  V o(n);iota(o.begin(),o.end(),0);do{V q(n);for(int i=0;i<n;i++)q[o[i]]=i;P.push_back(q);}while(next_permutation(o.begin(),o.end()));
  N=P.size();W=(N+63)/64; for(int c=0;c<n;c++)for(int b=0;b<c;b++)for(int a=0;a<b;a++)T.push_back({a,b,c}); int m=T.size();
  bp.assign(m*6,B(W,0));bw.assign(m*4,B(W,0));ba.assign(m*64,B());
  for(int t=0;t<m;t++)for(size_t p=0;p<N;p++){int k=pat(P[p][T[t][0]],P[p][T[t][1]],P[p][T[t][2]]);bp[t*6+k][p/64]|=1ULL<<(p%64);for(int r=0;r<4;r++)if(R4[r]>>k&1)bw[t*4+r][p/64]|=1ULL<<(p%64);}
  int np=0; for(int b=0;b<n;b++)for(int a=0;a<b;a++){rev[np]=B(W,0);for(size_t p=0;p<N;p++)if(P[p][a]>P[p][b])rev[np][p/64]|=1ULL<<(p%64);np++;}
  auto eval=[&](const V&w,B&D,int&sz,int&add,int&fix){ D=bw[w[0]]; for(int t=1;t<m;t++){U*d=D.data();const U*e=bw[t*4+w[t]].data();for(size_t i=0;i<W;i++)d[i]&=e[i];}
    vector<int> nz; sz=0; for(size_t i=0;i<W;i++)if(D[i]){nz.push_back(i);sz+=__builtin_popcountll(D[i]);}
    fix=0; for(int j=0;j<np;j++){bool r=false;for(int i:nz)if(D[i]&rev[j][i]){r=true;break;} if(!r)fix++;}
    B A(W,~0ULL); bool cop=true; for(int t=0;t<m;t++){int S=0;for(int k=0;k<6;k++){for(int i:nz)if(D[i]&bp[t*6+k][i]){S|=1<<k;break;}}
      if(__builtin_popcount(S)<4)cop=false; int al=0;for(int k=0;k<6;k++)if(allowed[S|1<<k])al|=1<<k; if(al==63)continue; B&q=ba[t*64+al]; if(q.empty()){q.assign(W,0);for(int k=0;k<6;k++)if(al>>k&1)for(size_t i=0;i<W;i++)q[i]|=bp[t*6+k][i];} for(size_t i=0;i<W;i++)A[i]&=q[i];}
    add=0; if(N%64)A[W-1]&=(1ULL<<(N%64))-1; for(size_t i=0;i<W;i++)add+=__builtin_popcountll(A[i]&~D[i]); };
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  int best=1e9; map<int,long> hist; long ev=0; set<vector<int>> seen; B D;
  while(el()<secs){ V w(m); int sz,add,fix; double cost;
    do{ for(auto&x:w)x=g()%4; eval(w,D,sz,add,fix);ev++;}while(0); auto cst=[&]{return sz+lam*min(add,100000)+(fix?0:15)+0.0;}; cost=cst();
    int steps=20000; for(int s=0;s<steps&&el()<secs;s++){ double Te=4.0*pow(0.05,(double)s/steps); V w2=w; int k=1+(g()%3==0)+(g()%6==0); while(k--)w2[g()%m]=g()%4; if(w2==w)continue; eval(w2,D,sz,add,fix);ev++; double c2=cst();
      if(add==0&&fix>0){ if(seen.size()<2000000){ vector<int> id; for(size_t i=0;i<W;i++)for(U x=D[i];x;x&=x-1)id.push_back(i*64+__builtin_ctzll(x)); if(seen.insert(id).second){hist[sz]++; if(sz<best){best=sz;printf("[%.0fs] n=%d nonample maximal size %d (n choose 2)+1=%d fixed %d:",el(),n,sz,n*(n-1)/2+1,fix);for(int p:id){V o(n);for(int i=0;i<n;i++)o[P[p][i]]=i+1;printf(" ");for(int x:o)printf("%d",x);}puts("");fflush(stdout);}}}}
      if(c2<=cost||exp((cost-c2)/Te)*4294967296.0>g()){w=w2;cost=c2;} } }
  printf("evals %ld; distinct nonample sizes:",ev);for(auto&h:hist)printf(" %d:%ld",h.first,h.second);puts("");
}
