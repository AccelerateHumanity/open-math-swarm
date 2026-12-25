// orbit model: w <-> p=w^{-1}rho ; right step by alpha in A : p -> p - 2(p,alpha)alpha, needs (p,alpha)>0.
// for beta: random MAXIMAL sets A (closed inside usable roots U) avoiding beta; test whether s_beta p0 reachable from p0 (p0=x^{-1}rho)
// usage: maxi n  m12 m13 .. (upper triangle; 0 => bilinear -1 ; negative m => value -|m|/100) maxheight trials xlen seconds seed
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V; int n; double B[10][10];
double ip(const V&a,const V&b){double s=0;for(int i=0;i<n;i++)for(int j=0;j<n;j++)s+=a[i]*B[i][j]*b[j];return s;}
struct H{size_t operator()(const vector<long long>&k)const{size_t h=1469598103934665603ull;for(auto x:k){h^=x+0x9e3779b97f4a7c15ull+(h<<6)+(h>>2);}return h;}};
vector<long long> key(const V&v){vector<long long>k(n);for(int i=0;i<n;i++)k[i]=llround(v[i]*1e4);return k;}
int main(int c,char**a){n=atoi(a[1]);int q=2;for(int i=0;i<n;i++){B[i][i]=1;for(int j=i+1;j<n;j++){int m=atoi(a[q++]);B[i][j]=B[j][i]=m==0?-1:m<0?m/100.0:-cos(M_PI/m);if(m==2)B[i][j]=B[j][i]=0;}}
 double mh=atof(a[q++]);int trials=atoi(a[q++]),xl=atoi(a[q++]);double secs=atof(a[q++]);mt19937 rg(atoi(a[q++]));
 vector<V>R;unordered_set<vector<long long>,H>seen;for(int i=0;i<n;i++){V v(n,0.);v[i]=1;R.push_back(v);seen.insert(key(v));}
 for(size_t k=0;k<R.size()&&R.size()<20000;k++)for(int i=0;i<n;i++){V v=R[k];double s=0;for(int j=0;j<n;j++)s+=B[i][j]*v[j];v[i]-=2*s;if(v[i]<-1e-6)continue;double h=0;for(double x:v)h+=x;if(h>mh)continue;if(seen.insert(key(v)).second)R.push_back(v);}
 sort(R.begin(),R.end(),[](const V&x,const V&y){return accumulate(x.begin(),x.end(),0.)<accumulate(y.begin(),y.end(),0.);});
 fprintf(stderr,"roots %zu\n",R.size());
 auto T0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-T0).count();};
 long tests=0,cand=0,states=0,multi=0;map<int,int>hist;
 while(el()<secs){int b=rg()%R.size();const V&be=R[b];
  // p0 represented by pairings with simple roots (dual coords) d_i=(p,alpha_i); start all 1
  V d(n,1.);for(int i=0;i<n;i++)d[i]=1+0.137*i;int L=xl?rg()%(xl+1):0;
  auto pr=[&](const V&d,const V&r){double s=0;for(int i=0;i<n;i++)s+=d[i]*r[i];return s;};
  auto refl=[&](V d,const V&r,double c){for(int i=0;i<n;i++){double s=0;for(int j=0;j<n;j++)s+=B[i][j]*r[j];d[i]-=2*c*s;}return d;};
  for(int k=0;k<L;k++){V s(n,0.);s[rg()%n]=1;d=refl(d,s,pr(d,s));}
  double cb=pr(d,be);if(cb<=1e-7)continue;
  // offset coordinates o=(p0-p)/2 : from 0 to cb*be. usable roots: coordinatewise bounded support
  vector<int>U;for(size_t i=0;i<R.size();i++){bool ok=(int)i!=b;for(int j=0;j<n;j++)if(be[j]<1e-9&&R[i][j]>1e-9)ok=0;if(ok)U.push_back(i);}
  // full graph
  struct St{V o,d;};vector<St>S;unordered_map<vector<long long>,int,H>id;V z(n,0.);S.push_back({z,d});id[key(z)]=0;
  vector<vector<pair<int,int>>>E;bool big=0;
  for(size_t k=0;k<S.size();k++){E.push_back({});if(S.size()>60000){big=1;break;}
   for(size_t ui=0;ui<=U.size();ui++){int u=ui<U.size()?U[ui]:b;double c=pr(S[k].d,R[u]);if(c<=1e-7)continue;V o=S[k].o;bool ok=1;for(int j=0;j<n;j++){o[j]+=c*R[u][j];if(o[j]>cb*be[j]+1e-6){ok=0;break;}}if(!ok)continue;
    auto K=key(o);auto it=id.find(K);int t;if(it==id.end()){t=S.size();id[K]=t;S.push_back({o,refl(S[k].d,R[u],c)});}else t=it->second;E[k].push_back({(int)ui,t});}}
  if(big)continue;V tg(n);for(int j=0;j<n;j++)tg[j]=cb*be[j];if(!id.count(key(tg)))continue;int tgt=id[key(tg)];
  // coreachable, usable labels
  int N=S.size();vector<vector<pair<int,int>>>Rv(N);for(int i=0;i<N;i++)for(auto&e:E[i])Rv[e.second].push_back({e.first,i});
  vector<char>co(N,0);vector<int>st{tgt};co[tgt]=1;while(st.size()){int x=st.back();st.pop_back();for(auto&e:Rv[x])if(!co[e.second]){co[e.second]=1;st.push_back(e.second);}}
  vector<int>re(U.size()+1,-1),W;for(int i=0;i<N;i++)if(co[i])for(auto&e:E[i])if(co[e.second]&&e.first<(int)U.size()&&re[e.first]<0){re[e.first]=W.size();W.push_back(U[e.first]);}
  int M=W.size();if(M<4||M>500)continue;W.push_back(b);states+=N;
  vector<vector<vector<short>>>cm(M+1,vector<vector<short>>(M+1));
  for(int i=0;i<M;i++)for(int j=i+1;j<M;j++){const V&x=R[W[i]],&y=R[W[j]];int p1=0,p2=1;double bd=0;for(int s=0;s<n;s++)for(int t=s+1;t<n;t++){double dd=fabs(x[s]*y[t]-x[t]*y[s]);if(dd>bd){bd=dd;p1=s;p2=t;}}double D=x[p1]*y[p2]-x[p2]*y[p1];
   for(int k=0;k<=M;k++)if(k!=i&&k!=j){const V&w=R[W[k]];double A=(w[p1]*y[p2]-w[p2]*y[p1])/D,C=(x[p1]*w[p2]-x[p2]*w[p1])/D;if(A<1e-7||C<1e-7)continue;bool ok=1;for(int s=0;s<n;s++)if(fabs(A*x[s]+C*y[s]-w[s])>1e-6){ok=0;break;}if(ok){cm[i][j].push_back(k);cm[j][i].push_back(k);}}}
  hist[min(N/100*100,5000)]++;
  for(int tr=0;tr<trials;tr++){vector<char>A(M+1,0);vector<int>mem;vector<int>pm(M);iota(pm.begin(),pm.end(),0);shuffle(pm.begin(),pm.end(),rg);
   if(tr&1){ // bias: take low or high roots first
     stable_sort(pm.begin(),pm.end(),[&](int x,int y){return (accumulate(R[W[x]].begin(),R[W[x]].end(),0.)<accumulate(R[W[y]].begin(),R[W[y]].end(),0.))==((tr>>1)&1)&&x!=y&&((x*7+y*13)%3);});}
   for(int g:pm)if(!A[g]){vector<int>add{g};vector<char>A2=A;A2[g]=1;vector<int>m2=mem;size_t q=0;bool bad=0;while(q<add.size()&&!bad){int x=add[q++];for(int y:m2){for(int k:cm[x][y])if(!A2[k]){A2[k]=1;add.push_back(k);if(k==M)bad=1;}}m2.push_back(x);}
     if(!bad){A=A2;mem=m2;}}
   tests++;vector<char>v(N,0);vector<int>s{0};v[0]=1;while(s.size()){int x=s.back();s.pop_back();for(auto&e:E[x])if(e.first<(int)U.size()&&co[e.second]&&!v[e.second]){int k=re[e.first];if(k>=0&&A[k]){v[e.second]=1;s.push_back(e.second);}}}
   if(v[tgt]){
     // greedy removal of labels to get a small label set
     vector<int> lab=mem;shuffle(lab.begin(),lab.end(),rg);vector<char>K(M+1,0);for(int g:lab)K[g]=1;vector<int>lastp;
     auto rch=[&]{vector<int>pa(N,-2),pl(N,-1);vector<int>qu{0};pa[0]=-1;for(size_t h=0;h<qu.size();h++){int x=qu[h];for(auto&e:E[x])if(e.first<(int)U.size()&&co[e.second]&&pa[e.second]==-2){int k=re[e.first];if(k>=0&&K[k]){pa[e.second]=x;pl[e.second]=k;qu.push_back(e.second);}}}if(pa[tgt]==-2)return false;lastp.clear();for(int x=tgt;x;x=pa[x])lastp.push_back(pl[x]);reverse(lastp.begin(),lastp.end());return true;};
     for(int g:lab){K[g]=0;if(!rch())K[g]=1;}rch();
     printf("PATH beta");for(double x:be)printf(" %.4f",x);printf(" L=%d :",L);for(int g:lastp){printf(" (");for(int j=0;j<n;j++)printf("%.4f%s",R[W[g]][j],j<n-1?",":"");printf(")");}puts("");fflush(stdout);
     cand++;if(cand>8)return 0;continue;printf("CANDIDATE beta");for(double x:be)printf(" %.4f",x);printf(" L=%d |A|=%zu N=%d A:",L,mem.size(),N);for(int g:mem){printf(" (");for(double x:R[W[g]])printf("%.3f ",x);printf(")");}puts("");fflush(stdout);if(cand>5)return 0;}
  }}
 printf("%s... n=%d tests %ld states %ld cand %ld hist:",a[2],n,tests,states,cand);for(auto&h:hist)printf(" %d:%d",h.first,h.second);puts("");}
