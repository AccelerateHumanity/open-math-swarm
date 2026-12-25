// Exhaustive search. Usage: search n kmin kmax linear(0/1)
// Over all sets of edges with sizes in [kmin,kmax] on n labelled vertices, counts
// hypergraphs with an optimal VALID burning sequence containing no minimum lazy burning set.
#include <bits/stdc++.h>
using namespace std; typedef unsigned U;
int n; U full; vector<U> C; int m; U ed[64]; 
inline U step(U F){U G=F; for(int i=0;i<m;i++){U r=ed[i]&~F; if(r&&!(r&(r-1)))G|=r;} return G;}
U stp[1<<8]; bool lazy_[1<<8];
bool vis; int b;
int bfs(vector<set<U>>*){return 0;}
int main(int c,char**v){ n=atoi(v[1]);int a=atoi(v[2]),z=atoi(v[3]),lin=atoi(v[4]); full=(1u<<n)-1;
 for(U s=0;s<=full;s++){int p=__builtin_popcount(s); if(p>=a&&p<=z)C.push_back(s);}
 int M=C.size(); map<string,long long> cnt; map<string,string> ex;
 for(unsigned long long E=0;E<(1ull<<M);E++){ 
  m=0; for(int i=0;i<M;i++)if(E>>i&1)ed[m++]=C[i];
  if(lin){bool ok=true;for(int i=0;i<m&&ok;i++)for(int j=0;j<i;j++)if(__builtin_popcount(ed[i]&ed[j])>1){ok=false;break;} if(!ok)continue;}
  // symmetry: vertex degrees nonincreasing
  {int pd=99;bool ok=true;for(int x=0;x<n;x++){int d=0;for(int i=0;i<m;i++)d+=ed[i]>>x&1; if(d>pd){ok=false;break;}pd=d;} if(!ok)continue;}
  for(U s=0;s<=full;s++)stp[s]=step(s);
  int bl=99; for(U s=0;s<=full;s++){U F=s,G;while((G=stp[F])!=F)F=G; lazy_[s]=F==full; if(lazy_[s])bl=min(bl,__builtin_popcount(s));}
  // layers of (fire, sourceset)
  vector<pair<U,U>> L{{0,0}}; int r=0; bool done=false; vector<U> opt;
  while(!done){ r++; vector<pair<U,U>> N; for(auto&p:L)for(int x=0;x<n;x++)if(!(p.first>>x&1)){U F=stp[p.first]|1u<<x; N.push_back({F,p.second|1u<<x}); if(F==full){done=true;opt.push_back(p.second|1u<<x);}}
   sort(N.begin(),N.end());N.erase(unique(N.begin(),N.end()),N.end());L=N;}
  int worst=0;U ws=0; for(U S:opt){int g=99; for(U T=S;T;T=(T-1)&S)if(lazy_[T])g=min(g,__builtin_popcount(T)); if(g-bl>worst)worst=g-bl,ws=S;}
  if(worst){ U R=1,Q; while(true){Q=R;for(int i=0;i<m;i++)if(ed[i]&Q)Q|=ed[i]; if(Q==R)break;R=Q;} bool conn=R==full;
   bool anti=true;for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(i!=j&&(ed[i]&ed[j])==ed[i])anti=false;
   string key=string(conn?"conn":"disc")+(anti?" antichain":" nested")+" gap"+to_string(worst); cnt[key]++; 
   string o="b="+to_string(r)+" bL="+to_string(bl)+" m="+to_string(m)+" S={";for(int x=0;x<n;x++)if(ws>>x&1)o+=to_string(x);o+="} E=";for(int i=0;i<m;i++){for(int x=0;x<n;x++)if(ed[i]>>x&1)o+=to_string(x);o+=" ";}
   if(!ex.count(key)||m<stoi(ex[key].substr(ex[key].find("m=")+2)))ex[key]=o;}
 }
 for(auto&p:cnt)cout<<p.first<<": "<<p.second<<"  fewest edges: "<<ex[p.first]<<"\n"; cout<<"done n="<<n<<" sizes "<<a<<".."<<z<<" linear="<<lin<<"\n";}
