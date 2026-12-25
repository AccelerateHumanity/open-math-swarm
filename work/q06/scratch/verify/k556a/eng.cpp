// multilinear free Lie algebra mod linearized 4-Engel over F_5, independent
#include <bits/stdc++.h>
using namespace std; typedef unsigned char u8; typedef string W; typedef map<W,int> P;
int n; const int p=5; map<W,int> idx; int D; vector<vector<u8>> piv; int rk=0;
P mul(const P&a,const P&b){P r;for(auto&x:a)for(auto&y:b)r[x.first+y.first]+=x.second*y.second;return r;}
bool has(const P&a){return a.begin()->first.find('0')!=W::npos;}
// elements containing letter 0 are stored only by words starting with 0
P br(const P&a,const P&b){ if(a.empty()||b.empty())return P();
 if(has(a))return mul(a,b); P r=mul(b,a); for(auto&x:r)x.second=-x.second; if(has(b))return r; for(auto&x:mul(a,b))r[x.first]+=x.second; return r;}
P ln(const W&w){P r{{W(1,w[0]),1}};for(size_t i=1;i<w.size();i++)r=br(r,P{{W(1,w[i]),1}});return r;}
bool ins(const P&v){vector<u8>x(D);for(auto&t:v)x[idx.at(t.first)]=((t.second%p)+p)%p;
 for(int i=0;i<D;i++)if(x[i]){ if(piv[i].empty()){int inv=1;while(inv*x[i]%p!=1)inv++;for(int j=i;j<D;j++)x[j]=x[j]*inv%p;piv[i]=x;rk++;return true;}
  u8 f=p-x[i];u8*a=x.data();const u8*b=piv[i].data();for(int j=i;j<D;j++){a[j]=(u8)(a[j]+f*b[j])%p;}}
 return false;}
long rows=0;
void eng(vector<W> bl,const W&rest0){ // all cyc. arrangements in each block (first = min), choice of z, all orders of rest
 vector<vector<P>> opt;for(auto&b:bl){vector<P>o;W t=b;do o.push_back(ln(t));while(next_permutation(t.begin()+1,t.end()));opt.push_back(o);}
 vector<int>c(5,0);while(1){
  for(int z=0;z<5;z++){vector<int>o;for(int i=0;i<5;i++)if(i!=z)o.push_back(i);P E;
   do{P r=opt[z][c[z]];for(int i:o)r=br(r,opt[i][c[i]]);for(auto&t:r)E[t.first]+=t.second;}while(next_permutation(o.begin(),o.end()));
   W rest=rest0;do{P r=E;for(char ch:rest)r=br(r,P{{W(1,ch),1}});rows++;ins(r);}while(next_permutation(rest.begin(),rest.end()));}
  int i=0;for(;i<5;i++){if(++c[i]<(int)opt[i].size())break;c[i]=0;}if(i==5)break;}}
void part(int i,vector<W>&bl,W&rest){if(i==n){if(bl.size()==5)eng(bl,rest);return;}
 char ch='0'+i;for(size_t j=0;j<bl.size();j++){bl[j]+=ch;part(i+1,bl,rest);bl[j].pop_back();}
 if(bl.size()<5){bl.push_back(W(1,ch));part(i+1,bl,rest);bl.pop_back();}
 rest+=ch;part(i+1,bl,rest);rest.pop_back();}
int main(int c,char**v){n=atoi(v[1]);W w;for(int i=0;i<n;i++)w+=char('0'+i);W t=w;D=0;do idx[t]=D++;while(next_permutation(t.begin()+1,t.end()));piv.resize(D);
 vector<W>bl;W rest;part(0,bl,rest);printf("n=%d freeLie=%d rows=%ld rank=%d quotient=%d\n",n,D,rows,rk,D-rk);
 int k=n/2;vector<int>o;for(int i=1;i<k;i++)o.push_back(i);int got=0,tot=0;
 auto u=[&](int i){return ln(w.substr(2*i,2));};
 do{P r=u(0);for(int i:o)r=br(r,u(i));tot++;got+=ins(r);}while(next_permutation(o.begin(),o.end()));
 printf("u-brackets %d independent %d\n",tot,got);}
