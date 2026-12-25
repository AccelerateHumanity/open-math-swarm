// Random search for simple Lie algebras S over F_2 whose "semisimple parts" ad(y)^{2^m}
// generate a Lie algebra that does not contain ad S.   usage: simple2 seed seconds maxdim
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u; typedef vector<u> Mat; 
mt19937_64 R;
struct Lie{int d; vector<vector<u>> c; u br(u a,u b)const{u r=0;for(u x=a;x;x&=x-1){int i=__builtin_ctzll(x);for(u y=b;y;y&=y-1)r^=c[i][__builtin_ctzll(y)];}return r;}};
struct Ech{ vector<u> b; u red(u v)const{for(u w:b) if((v^w)<v) v^=w; return v;} bool add(u v){v=red(v); if(!v)return false; b.push_back(v); sort(b.rbegin(),b.rend()); return true;}};
typedef bitset<1024> B;
Lie fromSub(const Lie&L,const vector<u>&bas){ // subalgebra with basis
 int d=bas.size(); // coordinates through elimination
 vector<pair<u,u>> e; for(int i=0;i<d;i++){u v=bas[i],t=1ull<<i; for(auto&p:e) if((v^p.first)<v){v^=p.first;t^=p.second;} e.push_back({v,t}); sort(e.rbegin(),e.rend());}
 Lie M;M.d=d;M.c.assign(d,vector<u>(d)); for(int i=0;i<d;i++)for(int j=0;j<d;j++){u v=L.br(bas[i],bas[j]),t=0;for(auto&p:e) if((v^p.first)<v){v^=p.first;t^=p.second;} if(v){puts("not sub");exit(1);} M.c[i][j]=t;} return M;}
Lie quot(const Lie&L,const vector<u>&I){Ech E;for(u v:I)E.add(v); // full reduce
 vector<u> piv; u pm=0; for(u v:E.b) pm|=1ull<<(63-__builtin_clzll(v)); vector<int> f; for(int i=0;i<L.d;i++) if(!(pm>>i&1)) f.push_back(i);
 Lie M;M.d=f.size();M.c.assign(M.d,vector<u>(M.d)); for(int i=0;i<M.d;i++)for(int j=0;j<M.d;j++){u v=L.c[f[i]][f[j]]; 
   // reduce pivots from top
   for(u w:E.b){int p=63-__builtin_clzll(w); if(v>>p&1) v^=w;} u t=0; for(int k=0;k<M.d;k++) if(v>>f[k]&1) t|=1ull<<k; M.c[i][j]=t;} return M;}
vector<u> ideal(const Lie&L,u v){Ech E; vector<u> q; E.add(v);q.push_back(v); for(size_t i=0;i<q.size();i++){ for(int j=0;j<L.d;j++){u w=L.br(1ull<<j,q[i]); if(E.add(w)) q.push_back(w);} if((int)E.b.size()==L.d)break;} return E.b;}
vector<u> derived(const Lie&L){Ech E;for(int i=0;i<L.d;i++)for(int j=0;j<i;j++)E.add(L.c[i][j]);return E.b;}
vector<Lie> out;
void factors(Lie L){ while(L.d){auto D=derived(L); if((int)D.size()==L.d)break; L=fromSub(L,D);} if(L.d<3)return;
 u N=L.d<63?(1ull<<L.d):0; bool ex=L.d<=12; u T=ex?N-1:3000; for(u t=1;t<=T;t++){u v=ex?t:(t<=(u)L.d?1ull<<(t-1):(t%2?R()&(N-1):0)); if(!v){ // nonrandom: kernel-type elements: v in image/kernel of ad y powers
     u y=R()&(N-1); v=R()&(N-1); for(int k=0;k<40;k++){u w=L.br(y,v); if(!w)break; v=w;} }
   if(!v)continue; auto I=ideal(L,v); if((int)I.size()<L.d){factors(fromSub(L,I)); factors(quot(L,I)); return;}}
 out.push_back(L);}
typedef vector<u> M; // d columns: image of e_j
M mul(const M&a,const M&b){int d=a.size();M r(d);for(int j=0;j<d;j++){u v=0;for(u x=b[j];x;x&=x-1)v^=a[__builtin_ctzll(x)];r[j]=v;}return r;}
B flat(const M&a){int d=a.size();B r;for(int j=0;j<d;j++)for(int i=0;i<d;i++)if(a[j]>>i&1)r[j*d+i]=1;return r;}
struct EB{ map<int,B> b; bool red(B&v){ for(;;){int p=v._Find_first(); if(p>=1024)return false; auto it=b.find(p); if(it==b.end())return true; v^=it->second;} } bool add(B v){ if(!red(v))return false; b[v._Find_first()]=v; return true;}};
M adm(const Lie&L,u y){M r(L.d);for(int j=0;j<L.d;j++)r[j]=L.br(y,1ull<<j);return r;}
M spart(const Lie&L,u y){M a=adm(L,y); for(int k=1;k<2*L.d;k*=2) a=mul(a,a); return a;}
int rnk(const M&a){Ech E;int r=0;for(u v:a)r+=E.add(v);return r;}
// returns true if contains ad S
bool test(const Lie&L,int&dimA){ EB E; vector<M> gens; auto contains=[&]{for(int i=0;i<L.d;i++){B f=flat(adm(L,1ull<<i)); if(E.red(f))return false;}return true;};
 vector<M> q; u N=1ull<<L.d; auto push=[&](const M&s){ if(!E.add(flat(s)))return; q.push_back(s); gens.push_back(s);
   for(size_t i=0;i<q.size();i++) for(size_t g=0;g<gens.size();g++){M a=mul(q[i],gens[g]),b=mul(gens[g],q[i]);for(int k=0;k<L.d;k++)a[k]^=b[k]; if(E.add(flat(a)))q.push_back(a);} };
 u T=L.d<=16?N-1:20000; for(int t=0;t<60;t++){push(spart(L,R()&(N-1))); if(t%6==5&&contains()){dimA=E.b.size();return true;}}
 for(u t=1;t<=T;t++){push(spart(L,L.d<=16?t:R()&(N-1))); if(t%1024==0&&contains()){dimA=E.b.size();return true;}} dimA=E.b.size(); return contains();}

// ambient: W(m;n) over F_2 with divided powers, as abstract Lie algebra of dim m*2^|n| <= 64
bool binodd(int a,int b){return ((a&b)==0);} // C(a+b,a) odd
Lie Wn(vector<int> n){int m=n.size(),tot=0;for(int x:n)tot+=x;int N=1<<tot;vector<int> sh(m);int s=0;for(int i=0;i<m;i++){sh[i]=s;s+=n[i];}
 auto comp=[&](int a,int i){return a>>sh[i]&((1<<n[i])-1);};
 Lie L;L.d=m*N;L.c.assign(L.d,vector<u>(L.d,0));
 auto pr=[&](int a,int b){return (a&b)?-1:a+b;}; // product of divided monomials: nonzero iff no carries
 auto der=[&](int a,int i){return comp(a,i)?a-(1<<sh[i]):-1;};
 for(int a=0;a<N;a++)for(int i=0;i<m;i++)for(int b=0;b<N;b++)for(int j=0;j<m;j++){u r=0;int t=der(b,i);if(t>=0){int q=pr(a,t);if(q>=0)r^=1ull<<(j*N+q);}t=der(a,j);if(t>=0){int q=pr(b,t);if(q>=0)r^=1ull<<(i*N+q);}L.c[i*N+a][j*N+b]=r;}return L;}
int main(int c,char**v){R.seed(atoi(v[1]));double S=atof(v[2]);size_t cap=atoi(v[3]);auto t0=time(0); map<string,pair<int,bool>> seen; long tries=0;
 vector<Lie> amb={Wn({1,1}),Wn({2,1}),Wn({1,1,1}),Wn({3}),Wn({4}),Wn({2,2}),Wn({3,1}),Wn({5}),Wn({2,1,1}),Wn({1,1,1,1}),Wn({4,1}),Wn({3,2})};
 vector<Lie> found;
 while(time(0)-t0<S){tries++; const Lie&G=(found.size()&&R()%4==0)?found[R()%found.size()]:amb[R()%amb.size()]; u N=G.d<64?(1ull<<G.d)-1:~0ull; int k=2+R()%4;
  Ech E;vector<u> q,g; int ty=R()%3; for(int i=0;i<k;i++){u x=0; if(ty==0||(ty==1&&i==0)){int s=1+R()%4;while(s--)x^=1ull<<(R()%G.d);} else if(ty==1){x=g.size()?G.br(g[0],1ull<<(R()%G.d))^(R()%2?1ull<<(R()%G.d):0):0;} else {x=1ull<<(R()%G.d);if(R()%4==0)x^=1ull<<(R()%G.d);} if(x&&E.add(x)){q.push_back(x);g.push_back(x);}}
  bool ok=true; for(size_t i=0;i<q.size()&&ok;i++)for(u y:g){u w=G.br(q[i],y);if(E.add(w)){q.push_back(w);if(q.size()>40){ok=false;break;}}}
  if(!ok||q.size()<3)continue; Lie L=fromSub(G,q);
  out.clear();factors(L); for(auto&s:out)if((size_t)s.d<=cap){
    map<pair<int,int>,int> h; u N=1ull<<s.d; string key=to_string(s.d)+":"; if(s.d<=10){for(u y=1;y<N;y++){h[{rnk(adm(s,y)),rnk(spart(s,y))}]++;} for(auto&p:h)key+=" "+to_string(p.first.first)+"/"+to_string(p.first.second)+"x"+to_string(p.second);} else {map<int,int> hh; mt19937_64 R2(5); for(int i=0;i<s.d;i++)for(int j=0;j<i;j++)hh[rnk(adm(s,(1ull<<i)^(1ull<<j)))]++; if(seen[to_string(s.d)+":"].first>300)continue;}
    if(seen.count(key)&&s.d<=10){seen[key].first++;if(seen[key].first>5)continue;} int da;bool r=test(s,da); auto&z=seen[key]; if(z.first==0){z.second=true;found.push_back(s);} z.first++; if(!r){if(z.second){printf("FAIL %s dimA=%d\n",key.c_str(),da);for(auto&row:s.c){for(u x:row)printf("%llu ",(unsigned long long)x);puts("");}fflush(stdout);}z.second=false;} }
 }
 printf("tries %ld\n",tries);for(auto&p:seen)printf("%s  count %d ok=%d\n",p.first.c_str(),p.second.first,p.second.second);}
