// Tests: J(w) = {a in I(w): {h <=_R w, a not in I(h)} has a greatest element}; is pbr(J(w)) = I(w)? dead ends?
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int n,N,M; double G[8][8]; vector<vector<double>> R; vector<vector<int>> refl;
int main(int c,char**v){
 string T=v[1]; n=atoi(v[2]); int samp=c>3?atoi(v[3]):0;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)G[i][j]=i==j?2:0;
 auto E=[&](int i,int j,double m){G[i][j]=G[j][i]=-2*cos(M_PI/m);};
 if(T=="A"||T=="B"||T=="H"||T=="F") for(int i=0;i+1<n;i++)E(i,i+1,3);
 if(T=="B")E(n-2,n-1,4); if(T=="H")E(0,1,5); if(T=="F")E(1,2,4);
 if(T=="D"){for(int i=0;i+2<n;i++)E(i,i+1,3);E(n-3,n-1,3);}
 auto dot=[&](const vector<double>&a,const vector<double>&b){double s=0;for(int i=0;i<n;i++)for(int j=0;j<n;j++)s+=a[i]*b[j]*G[i][j];return s;};
 auto find=[&](const vector<double>&a)->int{for(int k=0;k<(int)R.size();k++){double d1=0,d2=0;for(int i=0;i<n;i++)d1+=fabs(a[i]-R[k][i]),d2+=fabs(a[i]+R[k][i]);if(d1<1e-6)return k+1;if(d2<1e-6)return -(k+1);}return 0;};
 for(int i=0;i<n;i++){vector<double>e(n,0);e[i]=1;R.push_back(e);}
 for(size_t q=0;q<R.size();q++)for(int i=0;i<n;i++){auto a=R[q];a[i]-=dot(a,R[i]);if(!find(a))R.push_back(a);}
 N=R.size();refl.assign(N,vector<int>(N));
 for(int i=0;i<N;i++)for(int j=0;j<N;j++){auto a=R[j];double d=dot(a,R[i]);for(int k=0;k<n;k++)a[k]-=d*R[i][k];refl[i][j]=find(a);}
 auto act=[&](int i,int s){int r=refl[i][abs(s)-1];return s>0?r:-r;};
 typedef vector<signed char> P; map<P,int> id; vector<P> W; auto key=[&](const P&p){return P(p.begin(),p.begin()+n);};
 P p0(N);for(int j=0;j<N;j++)p0[j]=j+1; id[key(p0)]=0;W.push_back(p0);
 for(size_t q=0;q<W.size();q++)for(int i=0;i<n;i++){P p(N);for(int j=0;j<N;j++)p[j]=act(i,W[q][j]);if(!id.count(key(p))){id[key(p)]=W.size();W.push_back(p);}}
 M=W.size(); vector<u64> inv(M,0),invR(M,0);
 for(int w=0;w<M;w++)for(int j=0;j<N;j++)if(W[w][j]<0)inv[w]|=1ull<<(-W[w][j]-1),invR[w]|=1ull<<j;
 vector<vector<int>> mul(M,vector<int>(N)); // w t_a
 for(int w=0;w<M;w++)for(int a=0;a<N;a++){P k(n);for(int j=0;j<n;j++)k[j]=act(abs(W[w][a])-1,W[w][j]);mul[w][a]=id[k];}
 vector<int> ord(M);iota(ord.begin(),ord.end(),0);stable_sort(ord.begin(),ord.end(),[&](int a,int b){return __builtin_popcountll(inv[a])<__builtin_popcountll(inv[b]);});
 vector<vector<int>> mx(M,vector<int>(N,-1)); vector<u64> J(M,0);
 for(int w:ord)for(int a=0;a<N;a++){ if(!(inv[w]>>a&1)){mx[w][a]=w;continue;}
   int best=-1;bool ok=true;vector<int>cd;for(int s=0;s<n&&ok;s++)if(invR[w]>>s&1){int m=mx[mul[w][s]][a];if(m<0)ok=false;else cd.push_back(m);}
   if(!ok)continue;for(int m:cd)if(best<0||__builtin_popcountll(inv[m])>__builtin_popcountll(inv[best]))best=m;
   for(int m:cd)if(inv[m]&~inv[best])ok=false; if(ok){mx[w][a]=best;J[w]|=1ull<<a;}}
 vector<u64> Is(N);for(int a=0;a<N;a++)Is[a]=inv[mul[0][a]];
 long tot=0,bad=0,dead=0,deadst=0; mt19937 rng(1); vector<int>seen(M,0);int st=0; int shown=0;
 int K=samp?samp:M;
 for(int q=0;q<K;q++){int w=samp?rng()%M:q; for(int b=0;b<N;b++)if(inv[w]>>b&1&&!(J[w]>>b&1)){tot++;
   st++;vector<int>Q={0};seen[0]=st;vector<vector<int>>pre(1);vector<char>good(1,0);map<int,int>ix;ix[0]=0;
   for(size_t i=0;i<Q.size();i++){int u=Q[i];for(u64 x=J[w];x;x&=x-1){int a=__builtin_ctzll(x);int r=W[u][a];if(r<0||!(Is[b]>>(r-1)&1))continue;
     if(r-1==b){good[i]=1;continue;}
     int z=mul[u][a];if(seen[z]!=st){seen[z]=st;ix[z]=Q.size();Q.push_back(z);pre.push_back({});good.push_back(0);}pre[ix[z]].push_back(i);}}
   for(int i=(int)Q.size()-1;i>=0;i--)if(good[i])for(int p:pre[i])good[p]=1; // needs length order; iterate to fixpoint
   for(bool ch=true;ch;){ch=false;for(int i=0;i<(int)Q.size();i++)if(good[i])for(int p:pre[i])if(!good[p]){good[p]=1;ch=true;}}
   if(!good[0]){bad++; if(shown++<3){printf("BAD l(w)=%d b=",__builtin_popcountll(inv[w]));for(double z:R[b])printf("%.3g ",z);printf("J:");for(int i=0;i<N;i++)if(J[w]>>i&1){printf("(");for(double z:R[i])printf("%.3g ",z);printf(")");}puts("");}}
   int ds=0;for(char g:good)ds+=!g;if(ds){dead++;deadst+=ds;}}}
 printf("%s%d: (w,b) tested %ld, not in pbr(J) %ld, with dead ends %ld (states %ld)\n",T.c_str(),n,tot,bad,dead,deadst);
}
