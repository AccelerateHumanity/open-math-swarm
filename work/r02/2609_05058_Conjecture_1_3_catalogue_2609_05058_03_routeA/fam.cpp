// structured + annealed search over D-regular F on n vertices, D<=(n+2)/4
#include "common.h"
typedef vector<pair<int,int>> EL; typedef vector<vector<char>> Adj;
mt19937_64 g;map<pair<int,int>,vector<Tab>>T;long N=0,bad=0;
Tab&tab(int n,int r,int k){auto&v=T[{n,r}];while((int)v.size()<=k)v.emplace_back(n,r,g);return v[k];}
EL el(const Adj&A){EL E;int n=A.size();for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(A[i][j])E.push_back({i,j});return E;}
void show(const EL&E){for(auto&e:E)printf("%d-%d ",e.first,e.second);puts("");}
bool test(const Adj&A,const char*nm){int n=A.size();EL E=el(A);int d=0;for(int j=0;j<n;j++)d+=A[0][j];for(int i=0;i<n;i++){int e=0;for(int j=0;j<n;j++)e+=A[i][j];if(e!=d)return true;}
 if(d<1||4*d>n+2)return true;int r=rmin(E.size());N++;int b=0;for(int k=0;k<3;k++){b=max(b,tab(n,r,k).rank(E));if(b==(int)E.size())return true;}
 bad++;printf("BAD %s n=%d D=%d e=%zu r=%d rank=%d : ",nm,n,d,E.size(),r,b);show(E);fflush(stdout);return false;}
Adj cir(int n,vector<int>S){Adj A(n,vector<char>(n,0));for(int i=0;i<n;i++)for(int s:S){A[i][(i+s)%n]=A[(i+s)%n][i]=1;}return A;}
Adj bcir(int m,vector<int>S){Adj A(2*m,vector<char>(2*m,0));for(int i=0;i<m;i++)for(int s:S)A[i][m+(i+s)%m]=A[m+(i+s)%m][i]=1;return A;}
Adj blow(const Adj&Q,int m,bool cl){int q=Q.size();Adj A(q*m,vector<char>(q*m,0));for(int i=0;i<q*m;i++)for(int j=0;j<q*m;j++)if(i!=j)A[i][j]=(i/m==j/m)?cl:Q[i/m][j/m];return A;}
Adj uni(const Adj&X,const Adj&Y){int a=X.size(),b=Y.size();Adj A(a+b,vector<char>(a+b,0));for(int i=0;i<a;i++)for(int j=0;j<a;j++)A[i][j]=X[i][j];for(int i=0;i<b;i++)for(int j=0;j<b;j++)A[a+i][a+j]=Y[i][j];return A;}
bool sw(Adj&A,bool bip,array<int,4>&q){int n=A.size();for(int t=0;t<300;t++){int a=g()%n,b=g()%n,c=g()%n,d=g()%n;if(a==b||a==c||a==d||b==c||b==d||c==d)continue;if(!A[a][b]||!A[c][d]||A[a][d]||A[b][c])continue;if(bip&&((a<n/2)!=(c<n/2)))continue;
  A[a][b]=A[b][a]=A[c][d]=A[d][c]=0;A[a][d]=A[d][a]=A[b][c]=A[c][b]=1;q={a,b,c,d};return true;}return false;}
void unsw(Adj&A,array<int,4>q){auto[a,b,c,d]=q;A[a][b]=A[b][a]=A[c][d]=A[d][c]=1;A[a][d]=A[d][a]=A[b][c]=A[c][b]=0;}
int main(int c,char**v){string m=v[1];g.seed(atoi(v[2]));double lim=atof(v[3]);auto t0=chrono::steady_clock::now();auto el_=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 if(m=="exh"){ // all circulants, bicirculants, their blow-ups; n<=lim2
  int nm=atoi(v[4]);for(int n=4;n<=nm;n++){int h=n/2;for(long s=1;s<(1L<<h);s++){if(4*(2*__builtin_popcountl(s))>n+4)continue;vector<int>S;for(int i=0;i<h;i++)if(s>>i&1)S.push_back(i+1);test(cir(n,S),"circ");if(el_()>lim)goto e;}
   if(n%2==0){int k=n/2;for(long s=1;s<(1L<<k);s+=2){int p=__builtin_popcountl(s);if(4*p>n+2)continue;vector<int>S;for(int i=0;i<k;i++)if(s>>i&1)S.push_back(i);test(bcir(k,S),"bicirc");if(el_()>lim)goto e;}}
   printf("n=%d done N=%ld t=%.0f\n",n,N,el_());fflush(stdout);} }
 if(m=="rand"){ // random structured: blow-ups, unions, few switches from structured, n<=nm
  int nm=atoi(v[4]);auto rc=[&](int n,int d)->Adj{ // random d-regular-ish vertex-transitive piece on n vertices
     int ty=g()%4;if(ty==0&&n%2==0){int k=n/2;vector<int>p(k);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),g);p.resize(min(d,k));return bcir(k,p);}
     if(ty==1&&n%2==0){int k=n/2;vector<int>p;for(int i=0;i<min(d,k);i++)p.push_back(i);return bcir(k,p);}
     vector<int>p;int h=(n-1)/2;vector<int>q(h);iota(q.begin(),q.end(),1);if(ty!=2)shuffle(q.begin(),q.end(),g);for(int i=0;i<min(h,d/2);i++)p.push_back(q[i]);if(d%2&&n%2==0)p.push_back(n/2);return cir(n,p);};
  while(el_()<lim){int n=8+g()%(nm-7);int dm=(n+2)/4;int d=g()%3?dm:1+g()%dm;int ty=g()%4;
   if(ty==0)test(rc(n,d),"rc");
   else if(ty==1){int a=d+1+g()%n;if(n-a<d+1)continue;Adj A=uni(rc(a,d),rc(n-a,d));test(A,"uni");array<int,4>q;for(int k=g()%4;k>0;k--)sw(A,0,q);test(A,"uni+sw");}
   else if(ty==2){int q=3+g()%(n/2);int mm=max(2,(n/q));bool cl=g()%2;int dd=cl?(d-mm+1)/mm:d/mm;if(dd<0||q*mm>nm)continue;Adj Q=dd?rc(q,dd):Adj(q,vector<char>(q,0));Adj A=blow(Q,mm,cl);test(A,cl?"blowcl":"blow");array<int,4>z;for(int k=1+g()%5;k>0;k--)sw(A,0,z);test(A,"blow+sw");}
   else {Adj A=rc(n,d);array<int,4>z;for(int k=1+g()%(4*n);k>0;k--)sw(A,0,z);test(A,"rc+sw");}
  }}
 if(m=="ann"){ // anneal: minimise ranks in dimensions r-1,r-2,.. (guides towards structured graphs)
  int D=atoi(v[4]),n=atoi(v[5]);bool bip=atoi(v[6]);int best=1<<30;
  while(el_()<lim){Adj A;if(bip){vector<int>p;for(int i=0;i<D;i++)p.push_back(i);A=bcir(n/2,p);}else{vector<int>p;for(int i=1;i<=D/2;i++)p.push_back(i);if(D%2)p.push_back(n/2);A=cir(n,p);}
   array<int,4>q;for(int k=0;k<20*n;k++)sw(A,bip,q);int r=rmin(n*D/2);int L=1+g()%max(1,r-D+1);
   auto cost=[&](){EL E=el(A);int s=0;for(int k=0;k<=min(L,2);k++)s+=tab(n,r-(k==2?L:k),0).rank(E)*(k==0?3:1);return s;};
   int cu=cost();double Tm=3;int st=3000;for(int i=0;i<st&&el_()<lim;i++){double t=Tm*(1-(double)i/st)+.05;if(!sw(A,bip,q))break;int nc=cost();N++;if(nc<=cu||exp((cu-nc)/t)>(g()%1000000)/1e6)cu=nc;else unsw(A,q);
     if(i%1==0){EL E=el(A);if(cu==nc&&tab(n,r,0).rank(E)<(int)E.size())if(!test(A,"ann"))return 0;}}
   if(cu<best){best=cu;}printf("n=%d D=%d bip=%d L=%d final cost %d; rank in r-1: %d of %d\n",n,D,bip,L,cu,tab(n,r-1,0).rank(el(A)),min(n*D/2,r*(r-1)/2));fflush(stdout);}
 }
 e:printf("mode %s tested %ld bad %ld\n",m.c_str(),N,bad);}
