// Independent transcription of the Lean definitions (popFor/run/SC/Contains, stack top = front), checked against the paper.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
// pattern p (values), adjacency flags: a12, a23
struct P{const char*name;int p[3];bool a,b;};
bool contains(const V&l,const P&q){int m=l.size();
 for(int i=0;i<m;i++)for(int j=i+1;j<(q.a?min(m,i+2):m);j++)for(int k=j+1;k<(q.b?min(m,j+2):m);k++)
  if((l[i]<l[j])==(q.p[0]<q.p[1])&&(l[j]<l[k])==(q.p[1]<q.p[2])&&(l[i]<l[k])==(q.p[0]<q.p[2]))return true;
 return false;}
V SC(const V&t,const P&q){V S,o;for(int x:t){while(!S.empty()){V w;w.push_back(x);w.insert(w.end(),S.begin(),S.end());
  if(!contains(w,q))break;o.push_back(S[0]);S.erase(S.begin());}S.insert(S.begin(),x);}
 o.insert(o.end(),S.begin(),S.end());return o;}
bool av231(const V&l){int n=l.size();for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)if(l[k]<l[i]&&l[i]<l[j])return false;return true;}
string s(const V&v){string r;for(int x:v)r+=char('0'+x);return r;}
int main(){
 P c123{"123",{1,2,3},0,0},u123{"_123_",{1,2,3},1,1},u12_3{"_12_3",{1,2,3},1,0},u1_23{"1_23_",{1,2,3},0,1},u3_21{"3_21_",{3,2,1},0,1},u32_1{"_32_1",{3,2,1},1,0};
 V f={5,1,4,3,6,2};
 for(auto&q:{c123,u123,u12_3,u1_23})printf("Figure %s: 514362 -> %s\n",q.name,s(SC(f,q)).c_str());
 for(auto&q:{u1_23,u32_1,u3_21,u12_3}){printf("Sort_n %s:",q.name);for(int n=1;n<=7;n++){V t(n);iota(t.begin(),t.end(),1);int c=0;do c+=av231(SC(t,q));while(next_permutation(t.begin(),t.end()));printf(" %d",c);}puts("");}
 for(auto&q:{u1_23,u3_21})for(int n=2;n<=9;n++){map<V,int>M;V t(n);iota(t.begin(),t.end(),1);do M[SC(t,q)]++;while(next_permutation(t.begin(),t.end()));
  map<int,pair<int,string>,greater<int>>H;for(auto&e:M){auto&h=H[e.second];h.first++;if(h.first<=4)h.second+=" "+s(e.first);}
  printf("%s n=%d 2^(n-2)=%d 2^(n-3)=%g 2n-2=%d:",q.name,n,1<<(n-2),pow(2,n-3),2*n-2);int c=0;
  for(auto&h:H){if(c++>=3)break;printf(" [%d x%d%s]",h.first,h.second.first,h.second.first<=4?h.second.second.c_str():"");}
  if(n>=3)printf(" #{=2^(n-3)}=%d",H.count(1<<(n-3))?H[1<<(n-3)].first:0);puts("");}
}
