// Enumerate all peak-pit maximal Condorcet domains containing the identity, degree n<=6.
// Laws on i<j<k compatible with identity: iN3, jN3, jN1, kN1.
#include <bits/stdc++.h>
using namespace std; typedef bitset<720> B; int n; vector<vector<int>> P; vector<array<int,3>> T; vector<array<B,6>> pat; 
// pat[t][p]: orders whose restriction to t is pattern p (0 abc,1 acb,2 bac,3 bca,4 cab,5 cba)
int pp[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
vector<int> laws; // allowed masks, 4 peak-pit laws compatible with abc
bool okmask(int m){ for(int x=0;x<3;x++)for(int i=0;i<3;i++){bool u=false;for(int p=0;p<6;p++)if(m>>p&1&&pp[p][i]==x)u=true;if(!u)return true;}return false;}
struct H{size_t operator()(const B&b)const{return hash<B>()(b);}};
unordered_set<B,H> res, seen; long leaves=0;
int maskof(const B&d,int t){int m=0;for(int p=0;p<6;p++)if((d&pat[t][p]).any())m|=1<<p;return m;}
void rec(int t,const B&d){ // d closed set for chosen laws on triples <t
  while(t<(int)T.size()){int m=maskof(d,t);bool s=false;for(int l:laws)if((m&~l)==0)s=true;if(!s)break;t++;}
  if(t==(int)T.size()){leaves++;if(seen.insert(d).second){
     B bad; for(size_t u=0;u<T.size();u++){int m=maskof(d,u);for(int p=0;p<6;p++)if(!(m>>p&1)&&!okmask(m|1<<p))bad|=pat[u][p];}
     B all;for(size_t i=0;i<P.size();i++)all[i]=1; if((all&~bad&~d).none())res.insert(d);}return;}
  int m=maskof(d,t); set<int> done;
  for(int l:laws){ if(!done.insert(l&m).second)continue; B e=d; for(int p=0;p<6;p++)if(!(l>>p&1))e&=~pat[t][p]; rec(t+1,e);} }
int main(int c,char**v){n=atoi(v[1]);vector<int>q(n);iota(q.begin(),q.end(),0);do P.push_back(q);while(next_permutation(q.begin(),q.end()));
 for(int k=2;k<n;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++)T.push_back({i,j,k});
 pat.resize(T.size());for(size_t r=0;r<P.size();r++){vector<int>pos(n);for(int i=0;i<n;i++)pos[P[r][i]]=i;for(size_t t=0;t<T.size();t++)for(int p=0;p<6;p++)if(pos[T[t][pp[p][0]]]<pos[T[t][pp[p][1]]]&&pos[T[t][pp[p][1]]]<pos[T[t][pp[p][2]]])pat[t][p][r]=1;}
 for(int x=0;x<3;x++)for(int i=0;i<3;i+=2){int m=0;for(int p=0;p<6;p++)if(pp[p][i]!=x)m|=1<<p;if(m&1)laws.push_back(m);}
 B all;for(size_t i=0;i<P.size();i++)all[i]=1; rec(0,all);
 // isomorphism classes, connectivity, ampleness
 map<vector<int>,int> id;for(size_t i=0;i<P.size();i++)id[P[i]]=i;
 map<int,array<long,4>> tab; unordered_set<B,H> vis;
 for(auto&d:res){ if(vis.count(d))continue; vector<int> o;for(size_t i=0;i<P.size();i++)if(d[i])o.push_back(i);
   for(int g:o){vector<int>inv(n);for(int i=0;i<n;i++)inv[P[g][i]]=i;B e;for(int r:o){vector<int>w(n);for(int i=0;i<n;i++)w[i]=inv[P[r][i]];e[id[w]]=1;}if(!res.count(e)){puts("ERR");}vis.insert(e);}
   set<int> S(o.begin(),o.end());vector<int>st{o[0]};S.erase(o[0]);while(st.size()){auto w=P[st.back()];st.pop_back();for(int i=0;i+1<n;i++){swap(w[i],w[i+1]);int z=id[w];if(S.erase(z))st.push_back(z);swap(w[i],w[i+1]);}}
   bool amp=true;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){bool f=false;for(int r:o){int pa=0,pb=0;for(int i=0;i<n;i++){if(P[r][i]==a)pa=i;if(P[r][i]==b)pb=i;}if(pb<pa)f=true;}if(!f)amp=false;}
   bool cop=true;for(size_t t=0;t<T.size();t++)if(__builtin_popcount(maskof(d,t))!=4)cop=false;
   auto&a=tab[o.size()];a[0]++;a[1]+=S.empty();a[2]+=!amp;a[3]+=!cop;}
 printf("n=%d unitary=%zu leaves=%ld\nsize classes connected nonample noncopious\n",n,res.size(),leaves);for(auto&k:tab)printf("%d %ld %ld %ld %ld\n",k.first,k.second[0],k.second[1],k.second[2],k.second[3]);}
