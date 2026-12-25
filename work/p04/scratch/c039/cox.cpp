// usage: cox TYPE n mode ; tests Lim Conj 4.1 (br in closure) , 4.3
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef __uint128_t u128;
int n; double G[8][8]; // simple roots gram
vector<vector<double>> R; int N; // positive roots coords
vector<vector<int>> refl; // refl[i][j]: signed index of s_i(root_j): +k+1 or -(k+1)
int main(int c,char**v){
 string T=v[1]; n=atoi(v[2]); string mode=v[3];
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)G[i][j]=i==j?2:0;
 auto E=[&](int i,int j,double m){G[i][j]=G[j][i]=-2*cos(M_PI/m);};
 if(T=="A"||T=="B"||T=="H"||T=="F") for(int i=0;i+1<n;i++)E(i,i+1,3);
 if(T=="B")E(n-2,n-1,4); if(T=="H")E(0,1,5); if(T=="F")E(1,2,4);
 if(T=="D"){for(int i=0;i+2<n;i++)E(i,i+1,3);E(n-3,n-1,3);G[n-2][n-1]=G[n-1][n-2]=0;}
 if(T=="E"){for(int i=0;i+2<n;i++)E(i,i+1,3);E(2,n-1,3);}
 if(T=="I"){E(0,1,atoi(v[4]));}
 auto dot=[&](const vector<double>&a,const vector<double>&b){double s=0;for(int i=0;i<n;i++)for(int j=0;j<n;j++)s+=a[i]*b[j]*G[i][j];return s;};
 auto find=[&](const vector<double>&a)->int{ // signed
   for(int k=0;k<(int)R.size();k++){double d1=0,d2=0;for(int i=0;i<n;i++)d1+=fabs(a[i]-R[k][i]),d2+=fabs(a[i]+R[k][i]);if(d1<1e-6)return k+1;if(d2<1e-6)return -(k+1);}return 0;};
 for(int i=0;i<n;i++){vector<double>e(n,0);e[i]=1;R.push_back(e);}
 for(size_t q=0;q<R.size();q++)for(int i=0;i<n;i++){auto a=R[q];double d=dot(a,R[i]);a[i]-=d;if(!find(a))R.push_back(a);}
 N=R.size(); refl.assign(N,vector<int>(N));
 for(int i=0;i<N;i++)for(int j=0;j<N;j++){auto a=R[j];double d=dot(a,R[i]);for(int k=0;k<n;k++)a[k]-=d*R[i][k];refl[i][j]=find(a);assert(refl[i][j]);}
 // 2-closure: for pairs i<j list of roots in open cone
 vector<vector<u64>> cone(N,vector<u64>(N,0));
 for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j)for(int k=0;k<N;k++)if(k!=i&&k!=j){
   // solve k=a i+b j
   double p=dot(R[k],R[i]),q=dot(R[k],R[j]),r=dot(R[i],R[j]);double det=4-r*r;double a=(2*p-r*q)/det,b=(2*q-r*p)/det;
   if(a<1e-9||b<1e-9)continue;double e=0;for(int t=0;t<n;t++)e+=fabs(R[k][t]-a*R[i][t]-b*R[j][t]);if(e<1e-6)cone[i][j]|=1ull<<k;}
 auto close=[&](u64 A){u64 add=A,cl=A;while(add){int i=__builtin_ctzll(add);add&=add-1;u64 nw=0;for(u64 x=cl;x;x&=x-1)nw|=cone[i][__builtin_ctzll(x)];nw&=~cl;cl|=nw;add|=nw;}return cl;};
 fprintf(stderr,"N=%d\n",N);
 // group elements: enumerate W by images of simple roots (signed idx)
 typedef array<signed char,8> El; map<El,int> id; vector<El> W; 
 auto actroot=[&](int i,int s){int k=abs(s)-1;int r=refl[i][k];return s>0?r:-r;};
 El e0;e0.fill(0);for(int i=0;i<n;i++)e0[i]=i+1;
 // full perm of each element stored: w(root_j)
 vector<vector<signed char>> perm; vector<signed char> p0(N);for(int j=0;j<N;j++)p0[j]=j+1;
 id[e0]=0;W.push_back(e0);perm.push_back(p0);
 for(size_t q=0;q<W.size();q++)for(int i=0;i<n;i++){El x;x.fill(0);for(int j=0;j<n;j++)x[j]=actroot(i,W[q][j]);if(!id.count(x)){id[x]=W.size();W.push_back(x);vector<signed char>p(N);for(int j=0;j<N;j++)p[j]=actroot(i,perm[q][j]);perm.push_back(p);}}
 int M=W.size(); fprintf(stderr,"|W|=%d\n",M);
 vector<u64> inv(M,0); // Phi_w = pos roots a with w^{-1}a<0
 for(int w=0;w<M;w++)for(int j=0;j<N;j++)if(perm[w][j]<0)inv[w]|=1ull<<(-perm[w][j]-1);
 // reflections index in W and right multiplication: w t_a = t_{w(a)} w
 auto lmul=[&](int a,int w){El x;x.fill(0);for(int j=0;j<n;j++)x[j]=actroot(a,W[w][j]);return id[x];};
 vector<int> refW(N);vector<int> isr(M,-1);for(int a=0;a<N;a++){refW[a]=lmul(a,0);isr[refW[a]]=a;}
 vector<vector<int>> up(M,vector<int>(N)); // w t_a if length up (w(a)>0)
 for(int w=0;w<M;w++)for(int a=0;a<N;a++)up[w][a]=perm[w][a]>0?lmul(perm[w][a]-1,w):-1;
 mt19937_64 rng(1);
 vector<int> stamp(M,0);int st=0;
 auto br=[&](u64 A){st++;u64 res=0;vector<int>Q={0};stamp[0]=st;for(size_t q=0;q<Q.size();q++){int w=Q[q];for(u64 x=A;x;x&=x-1){int a=__builtin_ctzll(x);int z=up[w][a];if(z>=0&&stamp[z]!=st){stamp[z]=st;Q.push_back(z);if(isr[z]>=0)res|=1ull<<isr[z];}}}return res;};
 if(mode=="br"){ long cnt=0,bad=0; auto test=[&](u64 A){cnt++;u64 b=br(A);if(b&~A){bad++;if(bad<=5){printf("CEX 4.1 A=");for(int i=0;i<N;i++)if(A>>i&1){printf("(");for(double z:R[i])printf("%.3g ",z);printf(")");}printf(" new:");for(int i=0;i<N;i++)if((b&~A)>>i&1){printf("(");for(double z:R[i])printf("%.3g ",z);printf(")");}puts("");}}};
   if(N<=20){for(u64 A=0;A<(1ull<<N);A++)if(close(A)==A)test(A);}
   else {int K=atoi(v[4]);set<u64>seen;for(int k=0;k<K;k++){int sz=2+rng()%(2*n);u64 A=0;for(int t=0;t<sz;t++)A|=1ull<<(rng()%N);A=close(A);if(seen.insert(A).second)test(A);}}
   printf("%s%d br closed sets tested %ld bad %ld\n",T.c_str(),n,cnt,bad);}
 if(mode=="pbr"){ // pbr of A = set of roots b with chain: state (partial product w=t1..tr), next alpha: w(alpha) in Phi_{s_b}; end: w(alpha_l)=b
   // per target b: BFS over w with allowed step alpha in A and w(alpha) in Inv(s_b); 
   vector<u64> Isb(N);for(int b=0;b<N;b++)Isb[b]=inv[refW[b]];
   auto inP=[&](u64 A,int b){if(A>>b&1)return true;st++;vector<int>Q={0};stamp[0]=st;for(size_t q=0;q<Q.size();q++){int w=Q[q];for(u64 x=A;x;x&=x-1){int a=__builtin_ctzll(x);int r=perm[w][a];if(r<0||!(Isb[b]>>(r-1)&1))continue;if(r-1==b)return true;int z=up[w][a];if(stamp[z]!=st){stamp[z]=st;Q.push_back(z);}}}return false;};
   long K=c>4&&T!="I"?atol(v[4]):0;long cnt=0,bad=0;unordered_set<u64>seen;
   auto test=[&](int x,int y){u64 A=inv[x]|inv[y];if(N<60&&!seen.insert(A).second)return;u64 cl=close(A);cnt++;for(u64 z=cl&~A;z;z&=z-1){int b=__builtin_ctzll(z);if(!inP(A,b)){bad++;if(bad<=4){printf("CEX 4.3 l=%d,%d b=",__builtin_popcountll(inv[x]),__builtin_popcountll(inv[y]));for(double q:R[b])printf("%.3g ",q);printf(" A=");for(int i=0;i<N;i++)if(A>>i&1){printf("(");for(double q:R[i])printf("%.3g ",q);printf(")");}puts("");}break;}}};
   {long c1=0,c2=0;for(int k=0;k<20000;k++){u64 A=0;for(int t=0;t<4;t++)A|=1ull<<(rng()%N);u64 cl=close(A);c1++;for(u64 z=cl&~A;z;z&=z-1)if(!inP(A,__builtin_ctzll(z))){c2++;break;}}printf("control random 4-sets %ld, pbr not closed %ld\n",c1,c2);}
   if(!K){for(int x=0;x<M;x++)for(int y=0;y<x;y++)test(x,y);}else for(long k=0;k<K;k++)test(rng()%M,rng()%M);
   printf("%s%d pbr unions tested %ld bad %ld\n",T.c_str(),n,cnt,bad);}

 if(mode=="cone"){ long cnt=0,b1=0,b2=0; for(u64 A=1;A<(1ull<<N);A++)if(close(A)==A){cnt++;u64 I=~0ull;for(int w=0;w<M;w++)if((A&~inv[w])==0)I&=inv[w];
   u64 g=A;for(bool ch=true;ch;){ch=false;for(u64 x=g;x;x&=x-1){int i=__builtin_ctzll(x);for(u64 y=g;y;y&=y-1){int r=abs(refl[i][__builtin_ctzll(y)])-1;if(!(g>>r&1)){g|=1ull<<r;ch=true;}}}}
   if(I!=A)b1++; if((I&g)!=A){b2++;if(b2<4){printf("A=");for(int i=0;i<N;i++)if(A>>i&1){printf("(");for(double q:R[i])printf("%.3g ",q);printf(")");}printf(" extra ");for(int i=0;i<N;i++)if((I&g&~A)>>i&1){printf("(");for(double q:R[i])printf("%.3g ",q);printf(")");}puts("");}}}
   printf("%s%d cone: closed %ld  notconvex %ld  notconvex in generated subsystem %ld\n",T.c_str(),n,cnt,b1,b2);}
}
