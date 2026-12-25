// For random instances: enumerate the PO utility vectors, mark which are realised by an EFX allocation,
// then test whether candidate welfare rules always select an EFX one. Also histogram of #EFX+PO vectors.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> VI;
int n,T; mt19937_64 rng;
static void gen(int k,int c,VI&cur,vector<VI>&o){ if(k==1){cur.push_back(c);o.push_back(cur);cur.pop_back();return;} for(int x=0;x<=c;x++){cur.push_back(x);gen(k-1,c-x,cur,o);cur.pop_back();}}
int main(int argc,char**argv){ n=atoi(argv[1]); int mlo=atoi(argv[2]),mhi=atoi(argv[3]); double secs=atof(argv[4]); rng.seed(atol(argv[5])); int mode=atoi(argv[6]); int show=argc>7?atoi(argv[7]):0; T=1<<n;
 vector<pair<int,int>> R={{21,20},{5,4},{4,3},{3,2},{5,3},{7,4},{2,1},{9,4},{5,2},{8,3},{3,1},{7,2},{4,1},{5,1},{7,1},{40,1}};
 if(mode==1) R={{2,1},{3,1},{4,1},{5,1},{6,1},{8,1},{40,1}}; if(mode==2) R={{101,100},{1000,1}}; if(mode==3) R={{101,100},{3,2},{2,1},{5,2},{1000,1}};
 vector<double> ps={1e9,8,4,2,1,0.5,0}; vector<double> al={0,0.5,1}; vector<double> off={-1,-0.5,0,0.5,1}; // off in units of a_i*? see below
 vector<long> fail(ps.size()*al.size()*off.size()*2,0); map<int,long> hist; long ev=0; auto t0=chrono::steady_clock::now(); int shown=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){
  vector<int>a(n),b(n); for(int i=0;i<n;i++){auto r=R[rng()%R.size()];a[i]=r.first;b[i]=r.second;} int m=mlo+rng()%(mhi-mlo+1); VI c(T,0); int nt=2+rng()%5; VI ts; for(int i=0;i<nt;i++)ts.push_back(rng()%T); for(int i=0;i<m;i++)c[ts[rng()%nt]]++;
  VI ty; for(int t=0;t<T;t++)if(c[t])ty.push_back(t); int K=ty.size(); vector<vector<VI>> C(K); for(int k=0;k<K;k++){VI cur;gen(n,c[ty[k]],cur,C[k]);}
  // utility vectors -> efx flag via full enumeration
  map<VI,VI> best; /* vec-> an EFX choice or empty */ double sz=1; for(auto&x:C)sz*=x.size(); if(sz>1500000) continue;
  vector<VI> x(K); VI u(n,0),ch(K);
  // frontier through DP
  set<VI> L; L.insert(VI(n,0));
  for(int k=0;k<K;k++){ set<VI> N; for(auto&v:L)for(auto&q:C[k]){VI w=v;for(int i=0;i<n;i++)w[i]+=q[i]*((ty[k]>>i&1)?a[i]:b[i]);N.insert(w);} vector<VI> V(N.begin(),N.end()); vector<pair<double,int>> o; for(size_t z=0;z<V.size();z++){double s=0;for(int i=0;i<n;i++)s+=V[z][i]*2.0/(a[i]+b[i]);o.push_back({-s,(int)z});} sort(o.begin(),o.end()); vector<VI> F; for(auto&p:o){auto&s=V[p.second];bool d=false;for(size_t f=F.size();f-->0&&!d;){bool g=true;for(int i=0;i<n;i++)if(F[f][i]<s[i]){g=false;break;}d=g;} if(!d)F.push_back(s);} L=set<VI>(F.begin(),F.end()); }
  map<VI,VI> po; for(auto&v:L)po[v]=VI();
  function<void(int)> rec=[&](int k){ if(k==K){auto it=po.find(u); if(it==po.end()||!it->second.empty())return; for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){int v=0;bool sm=false,any=false;for(int q=0;q<K;q++){int y=C[q][ch[q]][j];if(y){any=true;if(ty[q]>>i&1)v+=y*a[i];else{v+=y*b[i];sm=true;}}} if(any&&v-(sm?b[i]:a[i])>u[i])return;} it->second=ch; return;}
   for(size_t z=0;z<C[k].size();z++){ch[k]=z;for(int i=0;i<n;i++)u[i]+=C[k][z][i]*((ty[k]>>i&1)?a[i]:b[i]);rec(k+1);for(int i=0;i<n;i++)u[i]-=C[k][z][i]*((ty[k]>>i&1)?a[i]:b[i]);} }; rec(0);
  int cnt=0; for(auto&p:po)cnt+=!p.second.empty(); hist[min(cnt,12)]++; ev++;
  bool pr=(cnt==0)||(cnt==1&&show&&shown<show&&po.size()>=5); if(pr){shown++;printf("%s cnt=%d r=",cnt?"inst":"FOUND",cnt);for(int i=0;i<n;i++)printf("%d/%d ",a[i],b[i]);for(int k=0;k<K;k++){printf(" ");for(int i=0;i<n;i++)printf("%d",ty[k]>>i&1);printf("x%d",c[ty[k]]);}printf(" npo %zu\n",po.size());for(auto&p:po)if(!p.second.empty()){printf("   u=");for(int i=0;i<n;i++)printf("%.2f ",p.first[i]/(double)b[i]);for(int k=0;k<K;k++){printf(" ");for(int i=0;i<n;i++)printf("%d",ty[k]>>i&1);printf(":");for(int i=0;i<n;i++)printf("%d",C[k][p.second[k]][i]);}puts("");}fflush(stdout);}
  int id=0; for(double p:ps)for(double A:al)for(double of:off)for(int kind=0;kind<2;kind++,id++){ // value (u + of*unit)/s, unit = small(1) or large(r)
    vector<double> bk; bool ok=false; bool have=false; for(auto&pp:po){ vector<double> key; double S=0; for(int i=0;i<n;i++){double r=a[i]/(double)b[i];double v=(pp.first[i]/(double)b[i]+of*(kind?r:1))/pow(r,A); if(p>1e8)key.push_back(v); else if(p==0)S+=v>1e-9?log(v):-1e4+v; else S-=v>1e-9?pow(v,-p):1e6-v;} if(p>1e8)sort(key.begin(),key.end()); else key={S};
      int cmp=0; if(have){for(size_t q=0;q<key.size()&&!cmp;q++)cmp=key[q]>bk[q]+1e-9?1:key[q]<bk[q]-1e-9?-1:0;} if(!have||cmp>0){bk=key;have=true;ok=!pp.second.empty();}else if(cmp==0)ok|=!pp.second.empty(); }
    if(!ok)fail[id]++; }
 }
 printf("ev %ld hist",ev);for(auto&p:hist)printf(" %d:%ld",p.first,p.second);puts(""); vector<pair<long,string>> o; int id=0; for(double p:ps)for(double A:al)for(double of:off)for(int kind=0;kind<2;kind++,id++){char s[99];sprintf(s,"p=%g scale r^%g off %g*%s",p,A,of,kind?"r":"1");o.push_back({fail[id],s});} sort(o.begin(),o.end()); for(int i=0;i<12;i++)printf("%ld %s\n",o[i].first,o[i].second.c_str());
}
