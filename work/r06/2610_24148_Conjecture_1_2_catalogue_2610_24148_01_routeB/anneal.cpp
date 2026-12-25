// Random walk / annealing over weight bases of an sl2-representation.
// Energy = log(#SCDs of the support graph). A state with 0 SCDs is a counterexample.
// usage: anneal seed seconds T n0 n1 ... nk   (rank sizes top to bottom)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef long long ll;
const u64 P=2147483647ULL;
u64 pw(u64 a,u64 e){u64 r=1;a%=P;while(e){if(e&1)r=r*a%P;a=a*a%P;e>>=1;}return r;}
u64 inv(u64 a){return pw(a,P-2);}
const int MX=12,ML=12;
int K; int n[ML];               // K ranks
struct St{ u64 E[ML][MX][MX],F[ML][MX][MX]; } s;
// E[l]: rank l+1 -> rank l, n[l] x n[l+1]; F[l]: rank l -> l+1, n[l+1] x n[l]
vector<vector<vector<int>>> cols; // cols[l]: list of colourings, vector of masks by colour index 0..min(l,K-1-l)
int depthc(int l){return min(l,K-1-l);} 
int mult(int c){return n[c]-(c?n[c-1]:0);} // colour c: chains starting at rank c
void gen(int l){ vector<vector<int>> out; vector<int> cur; int full=(1<<n[l])-1;
  function<void(int,int)> rec=[&](int c,int left){ if(c>depthc(l)){ if(!left) out.push_back(cur); return;}
    for(int m=left;;m=(m-1)&left){ if(__builtin_popcount(m)==mult(c)){cur.push_back(m);rec(c+1,left&~m);cur.pop_back();} if(!m)break;} };
  rec(0,full); cols.push_back(out);}
static double pt[1<<MX>>2][1<<MX>>2];
double count(const St&s){ vector<double> v(cols[0].size(),1.0);
  for(int l=0;l+1<K;l++){ int a=n[l],b=n[l+1]; int adj[MX];
    for(int i=0;i<a;i++){adj[i]=0;for(int j=0;j<b;j++) if(s.E[l][i][j]||s.F[l][j][i]) adj[i]|=1<<j;}
    pt[0][0]=1;
    for(int R=1;R<1<<a;R++){int i=__builtin_ctz(R),R2=R&(R-1),pc=__builtin_popcount(R); if(pc>b)continue;
      int C=(1<<pc)-1; while(C<1<<b){ double t=0; for(int m=C&adj[i];m;m&=m-1) t+=pt[R2][C&~(m&-m)]; pt[R][C]=t; int c=C&-C,r=C+c; C=(((r^C)>>2)/c)|r; } }
    vector<double> w(cols[l+1].size(),0.0); int cc=min(depthc(l),depthc(l+1));
    double tot=0;
    for(size_t x=0;x<v.size();x++) if(v[x]) for(size_t y=0;y<w.size();y++){ double t=v[x]; for(int c=0;c<=cc&&t;c++) t*=pt[cols[l][x][c]][cols[l+1][y][c]]; w[y]+=t; tot+=t;}
    if(!tot) return 0; v.swap(w);}
  double t=0; for(double x:v)t+=x; return t;}
void change(St&s,int l,int i,int j,u64 c){ // x_i += c x_j
  u64 mc=(P-c)%P;
  if(l>0){ for(int r=0;r<n[l-1];r++) s.E[l-1][r][i]=(s.E[l-1][r][i]+c*s.E[l-1][r][j])%P;
           for(int q=0;q<n[l-1];q++) s.F[l-1][j][q]=(s.F[l-1][j][q]+mc*s.F[l-1][i][q])%P;}
  if(l+1<K){ for(int r=0;r<n[l+1];r++) s.F[l][r][i]=(s.F[l][r][i]+c*s.F[l][r][j])%P;
             for(int q=0;q<n[l+1];q++) s.E[l][j][q]=(s.E[l][j][q]+mc*s.E[l][i][q])%P;}
}
bool check(const St&s){ // EF-FE=H on each rank
  for(int l=0;l<K;l++) for(int i=0;i<n[l];i++) for(int j=0;j<n[l];j++){ u64 t=0;
    if(l+1<K) for(int q=0;q<n[l+1];q++) t=(t+s.E[l][i][q]*s.F[l][q][j])%P;
    if(l>0) for(int q=0;q<n[l-1];q++) t=(t+P*P-s.F[l-1][i][q]*s.E[l-1][q][j])%P;
    ll h=i==j?(K-1-2*l):0; if(t!=(u64)((h+(ll)P)%(ll)P)) return false;} return true;}
int main(int c,char**v){ u64 seed=atoll(v[1]); double T0=atof(v[2]),Tmp=atof(v[3]); K=c-4; for(int i=0;i<K;i++)n[i]=atoi(v[4+i]);
  for(int l=0;l<K;l++)gen(l); mt19937_64 g(seed); memset(&s,0,sizeof s);
  // standard basis: in rank l element i belongs to colour with n[c-1]<=i<n[c]
  for(int l=0;l+1<K;l++) for(int i=0;i<min(n[l],n[l+1]);i++){ int co=0; while(n[co]<=i)co++; ll lam=K-1-2*co; ll k=l-co; // F v_k=v_{k+1}, E v_{k+1}=(k+1)(lam-k) v_k
     s.F[l][i][i]=1; s.E[l][i][i]=(k+1)*(lam-k);}
  St s0=s; double e=log(count(s)); auto t0=chrono::steady_clock::now(); u64 it=0,acc=0; map<int,u64> hist; double E0=e;
  while(1){ if(it%1024==0){ double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); if(el>T0)break; }
    it++; St t=s; int mv=1; if(g()%4==0)mv=2; if(g()%12==0)mv=3;
    for(int q=0;q<mv;q++){ int l=g()%K; if(n[l]<2)continue; int i=g()%n[l],j=g()%n[l]; if(i==j)continue;
      vector<u64> cs; // cancelling values
      auto tryc=[&](u64 a,u64 b){ if(a&&b) cs.push_back((P-a)*inv(b)%P); };
      if(l>0){for(int r=0;r<n[l-1];r++)tryc(t.E[l-1][r][i],t.E[l-1][r][j]); for(int r=0;r<n[l-1];r++) if(t.F[l-1][j][r]&&t.F[l-1][i][r]) cs.push_back(t.F[l-1][j][r]*inv(t.F[l-1][i][r])%P);}
      if(l+1<K){for(int r=0;r<n[l+1];r++)tryc(t.F[l][r][i],t.F[l][r][j]); for(int r=0;r<n[l+1];r++) if(t.E[l][j][r]&&t.E[l][i][r]) cs.push_back(t.E[l][j][r]*inv(t.E[l][i][r])%P);}
      u64 co; if(cs.empty()||g()%5==0){ co=g()%6+1; if(g()&1)co=P-co; } else co=cs[g()%cs.size()];
      change(t,l,i,j,co);}
    double cn=count(t);
    if(cn==0){ printf("FOUND seed %llu it %llu check %d\n",seed,it,(int)check(t)); for(int l=0;l+1<K;l++){ printf("E%d:",l); for(int i=0;i<n[l];i++){for(int j=0;j<n[l+1];j++)printf(" %llu",t.E[l][i][j]);printf(" ;");} printf("\nF%d:",l); for(int i=0;i<n[l+1];i++){for(int j=0;j<n[l];j++)printf(" %llu",t.F[l][i][j]);printf(" ;");} puts("");} fflush(stdout); return 0;}
    double ne=log(cn); if(ne<=e||exp((e-ne)/Tmp)*(1ULL<<32)>(g()&0xffffffff)){ s=t;e=ne;acc++; }
    hist[(int)min(20.0,e/log(2.0))]++;
    if(it%2000000==0){ s=s0;e=E0; }
  }
  printf("seed %llu none, it %llu acc %llu check %d hist",seed,it,acc,(int)check(s)); for(auto&x:hist)printf(" %d:%llu",x.first,x.second); puts("");}
