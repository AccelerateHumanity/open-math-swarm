// simulated annealing: maximise sum 1/a over finite sum-free F in [1,N], score r(F)*(1+1/S(F))
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; 
int N,W; typedef vector<u> B;
mt19937_64 rng;
double U(){return uniform_real_distribution<double>(0,1)(rng);}
inline bool get(const B&b,int i){return b[i>>6]>>(i&63)&1;}
void orshl(B&d,int s){int w=s>>6,r=s&63;for(int i=W-1;i>=w;i--){u v=d[i-w]<<r;if(r&&i-w-1>=0)v|=d[i-w-1]>>(64-r);d[i]|=v;}}
// blocked |= { a - t : t in sums}: use reversed sums rev[i]=sums[M-i], M=64W-1 ; a-t = i -> rev index M-a+i -> rev >> (M-a)
void orrev(B&bl,const B&s,int a){ // for words
  int M=64*W-1; int sh=M-a; int w=sh>>6,r=sh&63;
  auto rv=[&](int i)->u{ if(i>=W)return 0; u x=s[W-1-i]; x=__builtin_bswap64(x);x=((x&0x0f0f0f0f0f0f0f0fULL)<<4)|((x>>4)&0x0f0f0f0f0f0f0f0fULL);x=((x&0x3333333333333333ULL)<<2)|((x>>2)&0x3333333333333333ULL);x=((x&0x5555555555555555ULL)<<1)|((x>>1)&0x5555555555555555ULL);return x;};
  for(int i=0;i+w<W;i++){u v=rv(i+w)>>r; if(r)v|=rv(i+w+1)<<(64-r); bl[i]|=v;}}
double score(const vector<int>&F){double r=0,S=0;for(int a:F)r+=1.0/a,S+=a;return r*(1+1/S);}
B sums,bl;
void scan(vector<int>&F,int force){ // drop representable elements
  fill(sums.begin(),sums.end(),0);sums[0]=1;vector<int>G;for(int a:F){if(get(sums,a))continue;G.push_back(a);orshl(sums,a);}F=G;}
void fillup(vector<int>&F,double skip){
  int from=1;
  while(1){ fill(sums.begin(),sums.end(),0);sums[0]=1;fill(bl.begin(),bl.end(),0);
    // blocked by own representability: x in sums(F<x)
    int prev=0; B own(W,0);
    auto cp=[&](int lo,int hi){for(int i=lo;i<hi;){ if((i&63)==0&&i+64<=hi){own[i>>6]=sums[i>>6];i+=64;} else {if(get(sums,i))own[i>>6]|=1ULL<<(i&63);i++;}}};
    for(int a:F){cp(prev,a+1);prev=a+1;orrev(bl,sums,a);orshl(sums,a);} cp(prev,N+1);
    int x=-1;for(int i=from;i<=N;i++){ if((i&63)==0&&(own[i>>6]|bl[i>>6])==~0ULL){i+=63;continue;} if(!get(own,i)&&!get(bl,i)&&!binary_search(F.begin(),F.end(),i)&&U()>=skip){x=i;break;}}
    if(x<0)return; F.insert(lower_bound(F.begin(),F.end(),x),x); from=x+1; }}
int main(int c,char**v){int seed=atoi(v[1]);N=atoi(v[2]);double secs=atof(v[3]);double T0=atof(v[4]);int init=atoi(v[5]);rng.seed(seed);W=N/64+1;sums.assign(W,0);bl.assign(W,0);
 vector<int>F;if(init){for(int b=1;b<=init;b*=2)F.push_back(b);int q=atoi(v[6]);for(int k=1;q*k+1<=N;k++)F.push_back(q*k+1);scan(F,0);}
 fillup(F,0);double cur=score(F),best=cur;vector<int>bF=F;printf("init %.6f\n",cur);
 auto t0=chrono::steady_clock::now();long it=0;double el=0;
 while(1){ if(it%64==0){el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();if(el>secs)break;} it++;
  double T=T0*pow(0.01,el/secs); vector<int>G=F; int k=1+(U()<.4)+(U()<.2);
  for(int j=0;j<k&&G.size()>3;j++){int i=3+rng()%(G.size()-3); if(U()<.03)i=rng()%G.size(); G.erase(G.begin()+i);}
  if(U()<.7){int x=(int)exp(U()*log((double)N));x=max(1,min(N,x)); if(!binary_search(G.begin(),G.end(),x))G.insert(lower_bound(G.begin(),G.end(),x),x);scan(G,x);}
  fillup(G,U()<.5?0:.1);
  double s=score(G); if(s>=cur||U()<exp((s-cur)/T)){F=G;cur=s;if(s>best+1e-9){best=s;bF=G;}}
 }
 printf("seed %d N %d it %ld best %.7f :",seed,N,it,best);for(int a:bF)printf(" %d",a);puts("");}
