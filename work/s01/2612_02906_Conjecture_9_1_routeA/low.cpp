// Lower bounds B_m(lambda) <= c(W_m,S^lambda) <= g(rho_m,rho_m,lambda) (capped) and exact x_m(lambda)=chi^lambda(D_m).
// Usage: low MMAX   prints, for each m, every lambda (up to conjugation) with max(B(lambda),B(lambda')) <= |x|,
// and tables min_{N-l1=k} B, max_{N-l1<=k}|x|.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef vector<int> P;
const int NM=95; static ll cnt[NM+1][NM+1]; // cnt[n][k]= #partitions of n with parts <=k
void init(){for(int k=0;k<=NM;k++)cnt[0][k]=1;for(int n=1;n<=NM;n++){cnt[n][0]=0;for(int k=1;k<=NM;k++)cnt[n][k]=cnt[n][k-1]+(k<=n?cnt[n-k][min(k,n-k)]:0);}}
inline ll rk(const int*a,int len,int n){ll r=0;for(int i=0;i<len&&a[i]>0;i++){r+=cnt[n][a[i]-1];n-=a[i];}return r;} // rank: smaller first part first
const unsigned CAP=60000;
vector<vector<uint16_t>> B; vector<vector<int>> X;
struct Strip{ // enumerate eta: lo[i]<=eta_i<=lam_i, partition, removing K boxes
  int L,K; int lam[NM+2],lo[NM+2],eta[NM+2]; int suf[NM+2]; const uint16_t*T; int n; unsigned sum;
  void run(int i,int rem,int prev,ll r,int left){ // left: boxes of eta still to place
    if(sum>=CAP)return;
    if(i==L){ if(rem==0) sum+=T[r]; return;}
    int hi=min(lam[i],prev); int mn=max(lo[i],lam[i]-rem);
    if(rem>suf[i])return;
    for(int e=hi;e>=mn;e--){ int d=lam[i]-e; ll rr=r+(e>0?cnt[left][e-1]:0); run(i+1,rem-d,e,rr,left-e); if(sum>=CAP)return;}
  }
  unsigned go(const P&l,int K_,int gap,const uint16_t*T_,int nn){L=l.size();K=K_;T=T_;n=nn;sum=0;
    for(int i=0;i<L;i++){lam[i]=l[i];lo[i]=i+gap<L?l[i+gap]:0;} suf[L]=0;for(int i=L-1;i>=0;i--)suf[i]=suf[i+1]+lam[i]-lo[i];
    if(suf[0]<K)return 0; run(0,K,1000,0,nn); return min(sum,CAP);}
};
int main(int c,char**v){int MM=atoi(v[1]);init();B.resize(MM+1);X.resize(MM+1);B[0]={1};X[0]={1};
 for(int m=1;m<=MM;m++){int N=m*(m+1)/2;ll p=cnt[N][N];B[m].assign(p,1);X[m].assign(p,0);
  vector<int> Lk(N,INT_MAX),Xk(N,0); P l; Strip S; ll id=0;
  function<void(int,int)> gen=[&](int rem,int mx){ if(rem==0){
     ll r=rk(l.data(),l.size(),N); unsigned b=1;
     if(m>=2&&l[0]>=m) b=max(b,S.go(l,m,1,B[m-1].data(),N-m));
     if(m>=3&&b<CAP) b=max(b,S.go(l,2*m-1,4,B[m-2].data(),N-2*m+1));
     B[m][r]=b;
     if(m<=1) X[m][r]=1; else { int q=2*m-1, L=l.size(); // remove rim hooks via beta numbers
       int x=0; static int be[NM+2],e[NM+2]; for(int i=0;i<L;i++)be[i]=l[i]+L-1-i;
       for(int i=0;i<L;i++){int y=be[i]-q; if(y<0)continue; int j=i+1; while(j<L&&be[j]>y)j++; if(j<L&&be[j]==y)continue;
         int t=0; for(int a=0;a<L;a++){ if(a==i)continue; if(a==j)e[t++]=y; e[t++]=be[a]; } if(j==L)e[t++]=y;
         for(int a=0;a<L;a++)e[a]-=L-1-a; int val=X[m-2][rk(e,L,N-q)]; x+=((j-i-1)&1)?-val:val; }
       X[m][r]=x; }
     int k=N-l[0]; Lk[k]=min(Lk[k],(int)b); Xk[k]=max(Xk[k],abs(X[m][r])); return; }
    for(int a=min(rem,mx);a>=1;a--){l.push_back(a);gen(rem-a,a);l.pop_back();} };
  gen(N,N);
  ll bad=0; int mn=INT_MAX; vector<P> bl; 
  function<void(int,int)> chk=[&](int rem,int mx){ if(rem==0){ P t(l[0]);for(int i=0;i<l[0];i++){int s=0;while(s<(int)l.size()&&l[s]>i)s++;t[i]=s;}
     if(t>l)return; ll r=rk(l.data(),l.size(),N),r2=rk(t.data(),t.size(),N); int b=max(B[m][r],B[m][r2]),x=abs(X[m][r]);
     if(x!=abs(X[m][r2])){puts("conj error");exit(1);}
     if(N-l[0]>=2)mn=min(mn,b); if(b<=x){bad++; if(bl.size()<12)bl.push_back(l);} return;}
    for(int a=min(rem,mx);a>=1;a--){l.push_back(a);chk(rem-a,a);l.pop_back();} };
  chk(N,N);
  for(int k=1;k<N;k++)Xk[k]=max(Xk[k],Xk[k-1]);
  printf("m %d N %d parts %lld max|x| %d  min lower bound (depth>=2) %d  undecided %lld:",m,N,p,Xk[N-1],mn,bad);
  for(auto&q:bl){printf(" (");for(int a:q)printf("%d,",a);printf(")");} puts("");
  printf("L %d",m);for(int k=0;k<N;k++)printf(" %d",Lk[k]);printf("\nX %d",m);for(int k=0;k<N;k++)printf(" %d",Xk[k]);puts("");fflush(stdout);
  if(m>=2){vector<uint16_t>().swap(B[m-2]);vector<int>().swap(X[m-2]);}
 }}
