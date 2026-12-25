// Lower bounds for openings c1..c2 by policy improvement on growing families of remaining-sets.
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u;
struct H{size_t operator()(u x)const{x*=0x9E3779B97F4A7C15ull;return x^(x>>31);}};
int main(int ac,char**av){int n=atoi(av[1]),c1=atoi(av[2]),c2=atoi(av[3]),IT=atoi(av[4]);double eps=atof(av[5]);size_t MAXF=ac>6?atoll(av[6]):6000000;int S=n*(n+1)/2;u FULL=(1ull<<n)-1;
 auto pc=[](u m){return __builtin_popcountll(m);};
 auto sum=[&](u m){int s=0;while(m){s+=__builtin_ctzll(m)+1;m&=m-1;}return s;};
 vector<vector<double>> bin(n+1,vector<double>(n+1,0));for(int r=0;r<=n;r++){bin[r][0]=pow(.5,r);for(int k=1;k<=r;k++)bin[r][k]=bin[r-1][k-1]*.5+(k<r?bin[r-1][k]*.5:0);}
 auto cons=[&](u m){int r=pc(m),v[64],i=0;for(u t=m;t;t&=t-1)v[i++]=__builtin_ctzll(t)+1;int s=0;for(i=0;i<r;i++)s-=v[i];double e=0;for(int k=0;k<=r;k++){e+=bin[r][k]*s;if(k<r)s+=2*v[r-1-k];}return e;};
 unordered_set<u,H> F;
 int K0=ac>7?atoi(av[7]):3;function<void(int,u,int)> gen=[&](int pos,u m,int k){if(pos==n){F.insert(m);return;}gen(pos+1,m,k);int nk=k+((pos==0||!(m>>(pos-1)&1))?1:0);if(nk<=K0)gen(pos+1,m|(1ull<<pos),nk);};gen(0,0,0);
 vector<double> best(n+1,0);
 for(int it=0;it<IT;it++){
  for(int c=c1;c<=c2;c++)F.insert(FULL^(1ull<<(c-1)));F.insert(0);
  vector<vector<u>> L(n+1);for(u m:F)L[pc(m)].push_back(m);
  vector<unordered_map<u,uint32_t,H>> ix(n+1);vector<vector<size_t>> off(n+1);vector<vector<uint8_t>> pA(n+1),pB(n+1);
  for(int r=0;r<n;r++){sort(L[r].begin(),L[r].end());ix[r].reserve(L[r].size()*2);size_t t=0;for(size_t i=0;i<L[r].size();i++){ix[r][L[r][i]]=i;off[r].push_back(t);t+=(S-sum(L[r][i]))/2+1;}off[r].push_back(t);}
  vector<float> dummy;vector<double> P(off[0].back()),Q;for(size_t i=0;i<P.size();i++)P[i]=2*i+S%2;
  for(int r=1;r<n;r++){Q.assign(off[r].back(),0);pA[r].assign(Q.size(),0);pB[r].assign(Q.size(),0);
   #pragma omp parallel for schedule(dynamic,256)
   for(size_t q=0;q<L[r].size();q++){u m=L[r][q];int U=S-sum(m),p=U&1,l=U/2+1;double A[1300],B[1300];double K=cons(m);uint8_t*a=&pA[r][off[r][q]],*b=&pB[r][off[r][q]];
    // fallback values for the two half-turns: split child-by-child using commitment bounds
    int hi=64-__builtin_clzll(m),lo=__builtin_ctzll(m)+1;double Kh=cons(m^(1ull<<(hi-1))),Kl=cons(m^(1ull<<(lo-1)));
    for(int i=0;i<l;i++){int d=2*i+p;A[i]=d+hi+Kh;a[i]=128+hi;double t=lo-d+Kl;if(0){}B[i]=d-lo+Kl;b[i]=128+lo;double t2=hi-d+Kh;if(t2>B[i]){B[i]=t2;b[i]=128+hi;}}
    for(u t=m;t;t&=t-1){int c=__builtin_ctzll(t)+1;auto f=ix[r-1].find(m^(1ull<<(c-1)));if(f==ix[r-1].end())continue;const double*z=&P[off[r-1][f->second]];
     int pcx=(p+c)&1,s=(p+c-pcx)/2;for(int i=0;i<l;i++)if(z[i+s]>A[i]+1e-9){A[i]=z[i+s];a[i]=c;}
     for(int i=0;i<l;i++){double v=z[abs(2*i+p-c)/2];if(v>B[i]+1e-9){B[i]=v;b[i]=c;}}}
    for(int i=0;i<l;i++)Q[off[r][q]+i]=(A[i]+B[i])/2;}
   swap(P,Q);}
  printf("n=%d it=%d F=%zu ",n,it,F.size());vector<double> sc(n+1);
  for(int c=c1;c<=c2;c++){sc[c]=(S+P[off[n-1][ix[n-1][FULL^(1ull<<(c-1))]]+c/2])/2;}
  double mx=*max_element(sc.begin(),sc.end());for(int c=c1;c<=c2;c++)printf(" %d:%.7f(%.5f)",c,sc[c]/1,(mx-sc[c])/2);puts("");fflush(stdout);
  if(it+1==IT)break;
  unordered_set<u,H> R;
  for(int c=c1;c<=c2;c++){map<pair<u,int>,double> cur,nx;cur[{FULL^(1ull<<(c-1)),c}]=1;
   for(int r=n-1;r>=1;r--){nx.clear();unordered_map<u,double,H> ms;for(auto&[k,w]:cur){auto[m,d]=k;ms[m]+=w;
      auto f=ix[r].find(m);int x,y;if(f==ix[r].end()){x=64-__builtin_clzll(m);y=__builtin_ctzll(m)+1; if(d<0)swap(x,y);}
      else{size_t o=off[r][f->second]+d/2;x=pA[r][o]&127;y=pB[r][o]&127;}
      nx[{m^(1ull<<(x-1)),abs(d+x)}]+=w/2;nx[{m^(1ull<<(y-1)),abs(d-y)}]+=w/2;}
    for(auto&[m,w]:ms){R.insert(m);if(w<eps)continue;
      for(int i=0;i+1<n;i++)if(((m>>i)^(m>>(i+1)))&1)R.insert(m^(3ull<<i));
      if(w>=20*eps)for(int i=0;i+2<n;i++)if(((m>>i)^(m>>(i+2)))&1)R.insert(m^(5ull<<i));}
    swap(cur,nx);}}
  if(F.size()+R.size()>MAXF)F.clear();F.insert(R.begin(),R.end());}
}
