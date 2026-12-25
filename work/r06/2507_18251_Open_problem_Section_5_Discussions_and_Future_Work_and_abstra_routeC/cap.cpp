// Rule "capped Nash welfare": over PO allocations maximise prod(k_i*min(r_i,rho)+s_i) for rho in {r_j}; does some rho give EFX?
#include <bits/stdc++.h>
using namespace std; typedef vector<int> VI; typedef long double ld;
int n,T; mt19937_64 rng;
static void gen(int k,int c,VI&cur,vector<VI>&o){ if(k==1){cur.push_back(c);o.push_back(cur);cur.pop_back();return;} for(int x=0;x<=c;x++){cur.push_back(x);gen(k-1,c-x,cur,o);cur.pop_back();}}
int main(int argc,char**argv){ n=atoi(argv[1]); int mlo=atoi(argv[2]),mhi=atoi(argv[3]); double secs=atof(argv[4]); rng.seed(atol(argv[5])); int mode=atoi(argv[6]); int show=atoi(argv[7]); double lim=argc>8?atof(argv[8]):1e6; T=1<<n;
 vector<pair<int,int>> R={{21,20},{5,4},{4,3},{3,2},{5,3},{7,4},{2,1},{9,4},{5,2},{8,3},{3,1},{7,2},{4,1},{5,1},{7,1},{40,1}};
 if(mode==1) R={{2,1},{3,1},{4,1},{5,1},{6,1},{8,1},{40,1}}; if(mode==3) R={{101,100},{3,2},{2,1},{5,2},{1000,1}};
 long ev=0,nash=0,capf=0,zero=0; int shown=0; auto t0=chrono::steady_clock::now(); map<string,long> which;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){
  VI a(n),b(n); for(int i=0;i<n;i++){auto r=R[rng()%R.size()];a[i]=r.first;b[i]=r.second;} int m=mlo+rng()%(mhi-mlo+1); VI c(T,0); int nt=2+rng()%5; VI ts; for(int i=0;i<nt;i++)ts.push_back(rng()%T); for(int i=0;i<m;i++)c[ts[rng()%nt]]++;
  VI ty; for(int t=0;t<T;t++)if(c[t])ty.push_back(t); int K=ty.size(); vector<vector<VI>> C(K); double sz=1; for(int k=0;k<K;k++){VI cur;gen(n,c[ty[k]],cur,C[k]);sz*=C[k].size();} if(sz>lim)continue;
  set<VI> L; L.insert(VI(n,0));
  for(int k=0;k<K;k++){ set<VI> N; for(auto&v:L)for(auto&q:C[k]){VI w=v;for(int i=0;i<n;i++)w[i]+=q[i]*((ty[k]>>i&1)?a[i]:b[i]);N.insert(w);} vector<VI> V(N.begin(),N.end()); vector<pair<double,int>> o; for(size_t z=0;z<V.size();z++){double s=0;for(int i=0;i<n;i++)s+=V[z][i]*2.0/(a[i]+b[i]);o.push_back({-s,(int)z});} sort(o.begin(),o.end()); vector<VI> F; for(auto&p:o){auto&s=V[p.second];bool d=false;for(size_t f=F.size();f-->0&&!d;){bool g=true;for(int i=0;i<n;i++)if(F[f][i]<s[i]){g=false;break;}d=g;} if(!d)F.push_back(s);} L=set<VI>(F.begin(),F.end()); }
  // caps
  vector<int> cp(n); vector<ld> bv(n,-1); vector<char> bo(n,0); bool any=false; VI u(n,0),kk(n,0),ch(K); vector<VI> bch(n); VI ech; 
  function<void(int)> rec=[&](int k){ if(k==K){ if(!L.count(u))return; bool ok=true; for(int i=0;i<n&&ok;i++)for(int j=0;j<n;j++)if(i!=j){int v=0;bool sm=false,an=false;for(int q=0;q<K;q++){int y=C[q][ch[q]][j];if(y){an=true;if(ty[q]>>i&1)v+=y*a[i];else{v+=y*b[i];sm=true;}}} if(an&&v-(sm?b[i]:a[i])>u[i]){ok=false;break;}}
     if(ok){any=true;ech=ch;}
     for(int h=0;h<n;h++){ ld rho=a[h]/(ld)b[h]; ld P=1; int z=0; for(int i=0;i<n;i++){ld r=min(rho,a[i]/(ld)b[i]);int s=(u[i]-kk[i]*a[i])/b[i]; ld v=kk[i]*r+s; if(v==0)z++; else P*=v;} P*=powl(1e-12L,z); if(P>bv[h]*(1+1e-12L)){bv[h]=P;bo[h]=ok;bch[h]=ch;}else if(P>bv[h]*(1-1e-12L)&&ok){bo[h]=1;} } return;}
   for(size_t z=0;z<C[k].size();z++){ch[k]=z;for(int i=0;i<n;i++){bool l=ty[k]>>i&1;u[i]+=C[k][z][i]*(l?a[i]:b[i]);if(l)kk[i]+=C[k][z][i];}rec(k+1);for(int i=0;i<n;i++){bool l=ty[k]>>i&1;u[i]-=C[k][z][i]*(l?a[i]:b[i]);if(l)kk[i]-=C[k][z][i];}} }; rec(0);
  ev++; if(!any)zero++; int hm=0; for(int i=1;i<n;i++)if(a[i]*b[hm]>a[hm]*b[i])hm=i; if(!bo[hm])nash++; bool cok=false; for(int h=0;h<n;h++)cok|=bo[h]; if(!cok)capf++;
  if(!any||(!cok&&shown++<show)){ auto pa=[&](VI&w){for(int k=0;k<K;k++){printf(" ");for(int i=0;i<n;i++)printf("%d",ty[k]>>i&1);printf(":");for(int i=0;i<n;i++)printf("%d",C[k][w[k]][i]);}puts("");}; printf("%s r=",any?"capfail":"FOUND");for(int i=0;i<n;i++)printf("%d/%d ",a[i],b[i]);for(int k=0;k<K;k++){printf(" ");for(int i=0;i<n;i++)printf("%d",ty[k]>>i&1);printf("x%d",c[ty[k]]);}puts("");if(any){printf("  efx ");pa(ech);} for(int h=0;h<n;h++){printf("  rho=%d/%d",a[h],b[h]);pa(bch[h]);}fflush(stdout);}
 }
 printf("n=%d mode %d ev %ld zero %ld nashfail %ld capfail %ld\n",n,mode,ev,zero,nash,capf);
}
