// minimal resolution of F_p over F_pP with equivariant lift of an automorphism s of order r (p does not divide r)
// prints for each n: dim H^n and multiplicities of the kernel of each irreducible-ish factor via traces of s-powers -> nullity of (A^2+1), (A-1),(A+1) etc.
#include <bits/stdc++.h>
using namespace std; typedef unsigned char u8; typedef vector<u8> V;
int p; int inv_[256];
static inline void axpy(u8*a,const u8*b,int c,int n){ // a+=c*b mod p
  u8 pp=p; if(c==0)return;
  if(c==1){for(int i=0;i<n;i++){u8 t=a[i]+b[i]; a[i]=t>=pp?t-pp:t;}return;}
  if(c==p-1){for(int i=0;i<n;i++){u8 t=a[i]+pp-b[i]; a[i]=t>=pp?t-pp:t;}return;}
  unsigned short m=65536/p+1; for(int i=0;i<n;i++){unsigned short t=a[i]+c*b[i]; unsigned short q=((unsigned)t*m)>>16; a[i]=t-q*pp;}
}
struct Ech{ int n; vector<V> rows; vector<int> piv; vector<int> at; // at[col]=row
  Ech(int n):n(n),at(n,-1){}
  // reduce v on first n columns; v may be longer
  int red(V&v){int f=-1; int L=v.size(); for(int c=0;c<n;c++) if(v[c]){ int r=at[c]; if(r>=0) axpy(v.data()+c,rows[r].data()+c,p-v[c],L-c); else if(f<0) f=c; else {} } return f;}
  bool add(V v){int f=red(v); if(f<0)return false; int iv=inv_[v[f]]; for(auto&x:v)x=x*iv%p; at[f]=rows.size(); piv.push_back(f); rows.push_back(move(v)); return true;}
};
int N; vector<int> g[2], sg;
V act(const V&v,const vector<int>&pm){V w(v.size()); for(size_t b=0;b<v.size();b+=N)for(int i=0;i<N;i++)w[b+pm[i]]=v[b+i];return w;}
typedef vector<vector<int>> M;
V sact(const V&v,const M&S){int h=S.size(); V w(v.size(),0); for(int a=0;a<h;a++){ for(int b=0;b<h;b++)if(S[a][b]){int c=S[a][b]; for(int i=0;i<N;i++){int j=b*N+sg[i]; w[j]=(w[j]+c*v[a*N+i])%p;}}}return w;}
M mul(const M&A,const M&B){int n=A.size();M C(n,vector<int>(n,0));for(int i=0;i<n;i++)for(int k=0;k<n;k++)if(A[i][k])for(int j=0;j<n;j++)C[i][j]=(C[i][j]+A[i][k]*B[k][j])%p;return C;}
int nullity(M A){int n=A.size(),r=0;for(int c=0;c<n&&r<n;c++){int q=r;while(q<n&&!A[q][c])q++;if(q==n)continue;swap(A[q],A[r]);int iv=inv_[A[r][c]];for(auto&x:A[r])x=x*iv%p;for(int i=0;i<n;i++)if(i!=r&&A[i][c]){int f=p-A[i][c];for(int j=0;j<n;j++)A[i][j]=(A[i][j]+f*A[r][j])%p;}r++;}return n-r;}
int main(int ac,char**av){int nmax=atoi(av[1]); long cap=atol(av[2]); int id,r;
 while(scanf("%d %d %d %d",&p,&N,&id,&r)==4){
  for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)inv_[i]=j;
  vector<int>*P[3]={&g[0],&g[1],&sg}; for(auto q:P){q->resize(N);for(int&x:*q)scanf("%d",&x);}
  printf("p=%d |P|=%d #%d r=%d\n",p,N,id,r);
  M S(1,vector<int>(1,1)); int h=1; vector<V> K; // kernel in F_0=kP: augmentation ideal
  for(int i=1;i<N;i++){V v(N,0);v[i]=1;v[0]=p-1;K.push_back(v);}
  for(int n=1;n<=nmax;n++){
    int L=h*N; Ech R(L); 
    for(auto&v:K)for(int e=0;e<2;e++){V w=act(v,g[e]);axpy(w.data(),v.data(),p-1,L);R.add(move(w));}
    // quotient basis
    vector<V> top; int rr=R.rows.size(); { for(auto&v:K){ if((int)(R.rows.size())==(int)K.size())break; if(R.add(v))top.push_back(v);} }
    int hn=top.size();
    // matrix of s on K/rad: need coordinates. extended echelon: rebuild with tags
    Ech E(L); for(int i=0;i<rr;i++){V v=R.rows[i];v.resize(L+hn,0);E.at[R.piv[i]]=E.rows.size();E.piv.push_back(R.piv[i]);E.rows.push_back(v);}
    for(int i=0;i<hn;i++){V v=top[i];v.resize(L+hn,0);v[L+i]=1;int f=E.red(v);int iv=inv_[v[f]];for(auto&x:v)x=x*iv%p;E.at[f]=E.rows.size();E.rows.push_back(v);}
    M A(hn,vector<int>(hn));
    for(int i=0;i<hn;i++){V v=sact(top[i],S);v.resize(L+hn,0);int f=E.red(v);assert(f<0);for(int j=0;j<hn;j++)A[i][j]=(p-v[L+j])%p;}
    // average: u=(1/r) sum A^{-j} s^j(top)
    M Ai0;M I(hn,vector<int>(hn,0));for(int i=0;i<hn;i++)I[i][i]=1; M Ai=I;for(int j=0;j<r-1;j++)Ai=mul(Ai,A); assert(mul(Ai,A)==I);
    vector<V> cur=top,u(hn,V(L,0)); M Aj=I;
    for(int j=0;j<r;j++){for(int a=0;a<hn;a++)for(int b=0;b<hn;b++)axpy(u[a].data(),cur[b].data(),Aj[a][b],L); for(auto&c:cur)c=sact(c,S); Aj=mul(Aj,Ai);}
    int ir=inv_[r%p];for(auto&w:u)for(auto&x:w)x=x*ir%p;
    printf(" H^%d dim %d:",n,hn);
    { // r | p+1: weights +-j of s are eigenvalues of A+A^-1 = c_j in F_p; c_j by Chebyshev recursion from a c_1 of exact order r
      static int c1; if(n==1){ auto cj=[&](int c,int j){int a=2%p,b=c;for(int i=0;i<j;i++){int t=((c*b-a)%p+p)%p;a=b;b=t;}return a;};
        for(c1=0;c1<p;c1++){ if(cj(c1,r)!=2%p)continue; bool ok=true; for(int d=1;d<r;d++)if(r%d==0&&cj(c1,d)==2%p)ok=false; if(ok)break;} assert(c1<p);}
      M B=A; for(int i=0;i<hn;i++)for(int j=0;j<hn;j++)B[i][j]=(A[i][j]+Ai[i][j])%p; // Ai=A^-1
      static int j1; vector<int> w; int a=2%p,b=c1; for(int j=0;j<=r/2;j++){ M X=B; for(int i=0;i<hn;i++)X[i][i]=(X[i][i]+p-a)%p; w.push_back(nullity(X)); int t=((c1*b-a)%p+p)%p;a=b;b=t;}
      if(n==1)for(int j=0;j<=r/2;j++)if(w[j])j1=j;
      printf(" weights 0..r/2:");for(int x:w)printf(" %d",x); if(!w[0]&&!w[j1])printf("  <<<<<< AVOIDS D"); }
    puts("");fflush(stdout);
    if(n==nmax|| (long)hn*N>cap)break;
    // next kernel: F_n=kP^hn -> F_{n-1}, t_i x -> u_i x
    int Ln=hn*N; Ech D(L); vector<V> K2; 
    // images by BFS over group elements
    vector<vector<int>> ord; vector<int> par(N,-1),pg(N),q={0}; par[0]=0; for(size_t z=0;z<q.size();z++)for(int e=0;e<2;e++){int y=g[e][q[z]];if(par[y]<0){par[y]=q[z];pg[y]=e;q.push_back(y);}}
    for(int i=0;i<hn;i++){vector<V> im(N);im[0]=u[i];for(size_t z=1;z<q.size();z++)im[q[z]]=act(im[par[q[z]]],g[pg[q[z]]]);
      for(int x=0;x<N;x++){V v=move(im[x]);v.resize(L+Ln,0);v[L+i*N+x]=1;int f=D.red(v);if(f<0)K2.push_back(V(v.begin()+L,v.end()));else{int iv=inv_[v[f]];for(auto&y:v)y=y*iv%p;D.at[f]=D.rows.size();D.rows.push_back(move(v));}}}
    assert(D.rows.size()==K.size()); K=move(K2);h=hn;S=A;
  }}
}
