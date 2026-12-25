// Exact CPET decision for spiders S(a,b,c,1), a>=b>=c>=2.
// A type is realised iff some part p (the part at the centre) and disjoint sub-multisets B,C,D of the other parts with
// sums B<=b, C<=c, D<=1 satisfy p >= (b-B)+(c-C)+(1-D)+1 (all other parts then fit in the leg a). This is monotone
// in the multiset of parts, so a depth-first search over parts (largest first) can stop at the first success.
// usage: full n0 n1 step cmin cmax nodelimit
#include <bits/stdc++.h>
using namespace std; const int W=512; typedef bitset<W> BS;
int n,a,b,c; BS maskb; vector<BS> hi; // hi[x] = bits >= x and <=b
struct F{ vector<BS> f; }; // f[2*C+D]
static F emptyF(){F r; r.f.assign(2*(c+1),BS()); r.f[0][0]=1; return r;}
static void add(F&x,int q){ for(int C=c;C>=0;C--)for(int D=1;D>=0;D--){ BS t=x.f[2*C+D]; t|=(x.f[2*C+D]<<q)&maskb; if(C>=q)t|=x.f[2*(C-q)+D]; if(q==1&&D)t|=x.f[2*C]; x.f[2*C+D]=t;}}
static bool cross(const F&x,int p){ for(int C=0;C<=c;C++)for(int D=0;D<2;D++){int B=b+c-C+1-D+1-p; if(B<0)B=0; if(B<=b&&(x.f[2*C+D]&hi[B]).any())return true;} return false;}
struct St{ F all; vector<pair<int,F>> pr; };
static bool push(St&s,int q){ // returns true on success (type family realised)
  bool have=false; for(auto&z:s.pr)if(z.first==q)have=true;
  if(!have)s.pr.push_back({q,s.all});
  for(auto&z:s.pr)if(!(z.first==q&&!have))add(z.second,q);
  add(s.all,q);
  for(auto&z:s.pr)if(cross(z.second,z.first))return true; return false;}
long long nodes,lim; vector<int> cur;
static int dfs(const St&s,int rem,int mx){ // 1 = found missing type, 0 none, -1 limit
  if(rem==0)return 1; if(++nodes>lim)return -1;
  for(int q=min(rem,mx);q>=1;q--){ St t=s; cur.push_back(q); if(!push(t,q)){int r=dfs(t,rem-q,q); if(r)return r;} cur.pop_back(); }
  return 0;}
static bool ok(const vector<int>&t){ St s; s.all=emptyF(); for(int q:t)if(push(s,q))return true; return false;}
int main(int ac,char**v){ int n0=atoi(v[1]),n1=atoi(v[2]),st=atoi(v[3]),c0=atoi(v[4]),c1=atoi(v[5]); lim=atoll(v[6]);
 for(n=n0;n<=n1;n+=st){ int sv=0; string out; vector<vector<int>> killers;
  for(c=c0;c<=c1&&3*c<=n-2;c++)for(b=2*c+2;2*b+c<=n-2;b++){ a=n-2-b-c; if(n%2==0&&(b%2||c%2))continue;
   maskb.reset();for(int i=0;i<=b;i++)maskb[i]=1; hi.assign(b+1,BS()); for(int i=0;i<=b;i++)for(int j=i;j<=b;j++)hi[i][j]=1;
   bool dead=false; for(size_t i=0;i<killers.size();i++)if(!ok(killers[i])){dead=true;rotate(killers.begin(),killers.begin()+i,killers.begin()+i+1);break;}
   if(dead)continue;
   auto tr=[&](vector<int> t){ sort(t.rbegin(),t.rend()); if(!ok(t)){killers.insert(killers.begin(),t);if(killers.size()>40)killers.pop_back();return true;}return false;};
   for(int d=2;d<=b+c+2&&!dead;d++){ // d^k plus one or two other parts
     int r=n%d; vector<int> t(n/d,d); if(r)t.push_back(r); if(tr(t)){dead=true;break;}
     if(r&&n/d>=1){ t.assign(n/d-1,d); t.push_back(d+r); if(tr(t)){dead=true;break;} }
     for(int e=1;e<=3&&!dead;e++)if(n>=d*(r)&&0)break;
     for(int x=max(1,d-3);x<=d+3&&!dead;x++)for(int j=1;j*x<=n&&j<=d;j++)if(x!=d&&(n-j*x)%d==0){t.assign((n-j*x)/d,d);for(int i=0;i<j;i++)t.push_back(x);if(tr(t))dead=true;break;} }
   if(dead)continue;
   nodes=0;cur.clear(); St s; s.all=emptyF(); int r=dfs(s,n,n);
   if(r==1){ killers.insert(killers.begin(),cur); if(killers.size()>40)killers.pop_back(); string z; map<int,int> m; for(int q:cur)m[q]++; for(auto&p:m)z+=" "+to_string(p.first)+"^"+to_string(p.second); printf("  n=%d (%d,%d,%d,1) screened ok, missing%s nodes %lld\n",n,a,b,c,z.c_str(),nodes);}
   else {sv++; printf("*** n=%d S(%d,%d,%d,1) %s nodes %lld\n",n,a,b,c,r?"UNDECIDED":"CPET",nodes);} fflush(stdout);
  } if(n%50<st){printf("done n=%d\n",n);fflush(stdout);} } }
