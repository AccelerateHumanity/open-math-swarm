// m=4: rank of (C[S_10](e_p x e_q))^{K,chi}; K = product of symmetric groups on consecutive blocks, sign on the blocks flagged.
// matrix entry (g; t1,t2) = sum_{k in K} chi(k) <k g e_p,{t1}> <k g e_q,{t2}>
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef long long ll; const ll P=1000003;
const int N=10; int cp_[N],cq_[N],r_[N];
// coefficient of tabloid t (row of each entry) in e_T where T given by column index col[] and row row[]
static inline int coef(const int*col,const int*row,const int*t){ // each column c must hold rows 1..len bijectively, sign of perm
  int s=1; static int pos[6][6]; int seen[6]={0};
  for(int x=0;x<N;x++){int c=col[x]; if(seen[c]>>t[x]&1) return 0; seen[c]|=1<<t[x]; pos[c][row[x]]=t[x];}
  for(int c=1;c<=4;c++){int L=5-c; if(seen[c]!=((1<<(L+1))-2)) return 0; for(int i=1;i<=L;i++)for(int j=i+1;j<=L;j++) if(pos[c][i]>pos[c][j]) s=-s;}
  return s;}
ll pw(ll a,ll e){ll r=1;a%=P;while(e){if(e&1)r=r*a%P;a=a*a%P;e>>=1;}return r;}
int main(int c,char**v){ int target=atoi(v[1]); vector<int> bl,sg; for(int i=2;i<c;i++){int b=atoi(v[i]);bl.push_back(abs(b));sg.push_back(b<0);}
  int x=0; for(int r=1;r<=4;r++)for(int a=1;a<=5-r;a++){r_[x]=r;cp_[x]=a;cq_[x]=6-r-a;x++;}
  vector<pair<array<int,N>,int>> K; array<int,N> id; iota(id.begin(),id.end(),0); K.push_back({id,1}); int st=0;
  for(size_t b=0;b<bl.size();b++){ vector<pair<array<int,N>,int>> K2; vector<int> pr(bl[b]); iota(pr.begin(),pr.end(),0);
    do{int s=1; if(sg[b]) for(int i=0;i<bl[b];i++)for(int j=i+1;j<bl[b];j++) if(pr[i]>pr[j]) s=-s;
      for(auto&k:K){auto k2=k; for(int i=0;i<bl[b];i++)k2.first[st+i]=st+pr[i]; k2.second*=s; K2.push_back(k2);} }while(next_permutation(pr.begin(),pr.end())); K=K2; st+=bl[b];}
  mt19937 rng(5); int R=target*3+200,C=target+50; 
  vector<array<int,N>> T1(C),T2(C),G(R); array<int,N> base; for(int i=0;i<N;i++)base[i]=r_[i];
  auto rnd=[&](array<int,N>a){shuffle(a.begin(),a.end(),rng);return a;};
  // random combos to reduce degeneracy: each column is one tabloid pair, each row a group element; oversample columns
  int mult=4; C*=mult; T1.resize(C);T2.resize(C); for(int j=0;j<C;j++){T1[j]=rnd(base);T2[j]=rnd(base);} for(auto&g:G)g=rnd(id);
  vector<vector<int>> M(R,vector<int>(C));
  for(int i=0;i<R;i++){ // k g T : entry kg(x) in position of x
    vector<array<int,N>> CP(K.size()),CQ(K.size()),RR(K.size());
    for(size_t k=0;k<K.size();k++) for(int y=0;y<N;y++){int z=K[k].first[G[i][y]]; CP[k][z]=cp_[y];CQ[k][z]=cq_[y];RR[k][z]=r_[y];}
    for(int j=0;j<C;j++){ ll s=0; for(size_t k=0;k<K.size();k++){int a=coef(CP[k].data(),RR[k].data(),T1[j].data()); if(!a)continue; int b=coef(CQ[k].data(),RR[k].data(),T2[j].data()); s+=a*b*K[k].second;} M[i][j]=((s%P)+P)%P; }}
  int r=0; for(int col=0;col<C&&r<R;col++){int p=-1;for(int i=r;i<R;i++)if(M[i][col]){p=i;break;} if(p<0)continue; swap(M[p],M[r]); ll iv=pw(M[r][col],P-2);
    for(int i=r+1;i<R;i++)if(M[i][col]){ll f=M[i][col]*iv%P; for(int j=col;j<C;j++)M[i][j]=(M[i][j]+(P-f)*M[r][j])%P;} r++;}
  printf("K:");for(int i=2;i<c;i++)printf(" %s",v[i]); printf("  |K|=%zu  expected(S x S)=%d  rank(W)=%d\n",K.size(),target,r);}
