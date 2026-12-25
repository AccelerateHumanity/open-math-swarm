// Independent check. Input file: lines "len mask N  d0:w0 d1:w1 ..." (poset elements in linear-extension order,
// d_i = bitmask of the elements strictly below i, w_i = weight >= 1); last line "E e0 e1 ... em".
// 1. every line is re-derived from the poset: transitive, ideals counted by brute force over all subsets, size set recomputed.
// 2. for L = 1..m: no word of length L over {R,B} has gain(R)+gain(B) <= e_L - 1, by exhaustive search using only
//    (i) stacking of the verified lattices and single sets, (ii) the already proved e_j, j < L, with superadditivity.
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std; typedef unsigned long long u64;
struct Lat{u64 sizes;int span,count;};
vector<vector<Lat>> bySpan(64);vector<int> e;long visited=0;
int target,len;            // want: no word of length len with excess <= target
int val[2][512];           // val[c][i] = best number of sets of colour c using levels < i
string word;
bool good(const Lat&p,int c,int top){int base=top-p.span;for(u64 s=p.sizes;s;s&=s-1){int j=__builtin_ctzll(s);if((word[base+j]=='B')!=(c==1))return false;}return true;}
bool search(int i){visited++;if(i==len)return true;
  for(int c=0;c<2;c++){if(i==0&&c)continue; // colour exchange symmetry
    word[i]=c?'B':'R';int best=val[c][i]+1;
    // word restricted to the last 64 levels as a bit window, bit j = level i-63+j has colour c
    u64 win=0;for(int j=0;j<64&&j<=i;j++)if((word[i-j]=='B')==(c==1))win|=1ull<<(63-j);
    for(int s=2;s<=i&&s<64;s++)for(const Lat&p:bySpan[s])if(((p.sizes<<(63-s))&~win)==0){int v=val[c][i-s]+p.count;if(v>best){if(!good(p,c,i)){puts("window mismatch");exit(1);}best=v;}}
    val[c][i+1]=best;val[1-c][i+1]=val[1-c][i];
    int excess=val[0][i+1]+val[1][i+1]-(i+1);
    if(excess+e[len-i-1]<=target&&search(i+1))return true;}
  return false;}
int main(int ac,char**av){ifstream f(av[1]);string s;int n=0;
  while(getline(f,s)){istringstream z(s);if(s[0]=='E'){string t;z>>t;int x;while(z>>x)e.push_back(x);continue;}
    int l,N;u64 m;z>>l>>m>>N;vector<int>d,w;string t;while(z>>t){size_t c=t.find(':');d.push_back(atoi(t.substr(0,c).c_str()));w.push_back(atoi(t.substr(c+1).c_str()));}
    int k=d.size();bool ok=k>0&&k<20;for(int i=0;i<k&&ok;i++){if(w[i]<1||d[i]>>i)ok=false;for(int j=0;j<i;j++)if(d[i]>>j&1&&(d[j]&~d[i]))ok=false;}
    int cnt=0;u64 sz=0;int tot=0;for(int x:w)tot+=x;if(tot!=l||l>63)ok=false;
    if(ok)for(int I=0;I<1<<k;I++){bool id=true;int sum=0;for(int i=0;i<k;i++)if(I>>i&1){sum+=w[i];if(d[i]&~I)id=false;}if(id){cnt++;sz|=1ull<<sum;}}
    if(!ok||cnt!=N||sz!=m){cout<<"BAD LINE "<<s<<endl;return 1;}
    bySpan[l].push_back({m,l,N});n++;}
  cout<<n<<" lattices verified"<<endl;if(e.empty()||e[0]!=0)return 1;
  int bn=0,bd=1;for(size_t L=1;L<e.size();L++){len=L;word.assign(L,'?');val[0][0]=val[1][0]=0;target=e[L]-1;
    if(target>=0&&e[L]>e[L-1]&&search(0)){cout<<"FAIL at length "<<L<<" word "<<word<<endl;return 1;}
    if(e[L]<e[L-1]||e[L]*bd>bn*(int)L){if(e[L]<e[L-1])continue;bn=e[L];bd=L;cout<<"proved: every word of length "<<L<<" has excess >= "<<e[L]<<"  ratio "<<1+(double)bn/bd<<" nodes "<<visited<<endl;}}
  cout<<"ALL PROVED up to length "<<e.size()-1<<endl;}
