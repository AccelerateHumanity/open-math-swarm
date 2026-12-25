// free multilinear Lie algebra on n vars 0..n-1 over F_p, basis [0,x_s1,...,x_s(n-1)]; quotient by Engel-(p-1) T-ideal
#include <bits/stdc++.h>
using namespace std; typedef vector<int> W; typedef map<W,int> P; int p,n,E;
mt19937 rng(1);
void add(P&a,const W&w,int c){c=((c%p)+p)%p; if(!c)return; int&v=a[w]; v=(v+c)%p; if(!v)a.erase(w);}
P mul(const P&a,const P&b){P r; for(auto&x:a)for(auto&y:b){W w=x.first; w.insert(w.end(),y.first.begin(),y.first.end()); add(r,w,x.second*y.second);} return r;}
P sub(const P&a,const P&b){P r=a; for(auto&y:b)add(r,y.first,-y.second); return r;}
P br(const P&a,const P&b){return sub(mul(a,b),mul(b,a));}
// coefficient on left-normed basis starting with 0 = coefficient of assoc words starting with 0
map<W,int> idx; int D;
vector<vector<unsigned char>> piv; vector<char> has; int rk=0; int inv_[64];
bool reduce(vector<unsigned char>&v,bool ins){for(int i=0;i<D;i++)if(v[i]){ if(has[i]){int c=p-v[i];auto*q=piv[i].data();auto*r=v.data();for(int j=i;j<D;j++)r[j]=(r[j]+c*q[j])%p;} else { if(!ins)return true; int c=inv_[v[i]];for(int j=i;j<D;j++)v[j]=v[j]*c%p; piv[i]=v;has[i]=1;rk++;return true;}} return false;}
vector<unsigned char> vec(const P&a){vector<unsigned char>v(D,0);for(auto&x:a)if(x.first[0]==0)v[idx[x.first]]=x.second;return v;}
P lie(const W&w){P r;r[{w[0]}]=1;for(size_t i=1;i<w.size();i++){P g;g[{w[i]}]=1;r=br(r,g);}return r;}
P symm(P w,vector<P> y){ // sum over perms [w,y_s1..]
 int k=y.size(); vector<P> f(1<<k); f[0]=w; for(int m=1;m<(1<<k);m++)for(int i=0;i<k;i++)if(m>>i&1){P t=br(f[m^(1<<i)],y[i]);for(auto&x:t)add(f[m],x.first,x.second);} return f[(1<<k)-1];}
int main(int c,char**v){p=atoi(v[1]);n=atoi(v[2]);E=p-1; if(c>3)E=atoi(v[3]);
 for(int a=1;a<p;a++)for(int b=1;b<p;b++)if(a*b%p==1)inv_[a]=b;
 W w(n);iota(w.begin(),w.end(),0);D=0;do{idx[w]=D++;}while(next_permutation(w.begin()+1,w.end()));
 piv.resize(D);has.assign(D,0);
 // compositions: sizes (s0;s1>=..>=sE; r), s sums to n. sample until stable for each type
 vector<W> types; function<void(W,int,int)> g=[&](W t,int left,int mx){ if((int)t.size()==E+1){t.push_back(left);types.push_back(t);return;} for(int s=1;s<=min(left,t.size()==0?left:mx);s++){W u=t;u.push_back(s);g(u,left-s,t.size()==0?left:s);} }; g({},n,n);
 for(auto&t:types){int fail=0,used=0; while(fail<60){W q(n);iota(q.begin(),q.end(),0);shuffle(q.begin(),q.end(),rng);int pos=0;vector<P> parts;for(int i=0;i<=E;i++){parts.push_back(lie(W(q.begin()+pos,q.begin()+pos+t[i])));pos+=t[i];}
   P w0=parts[0];parts.erase(parts.begin());P r=symm(w0,parts);for(;pos<n;pos++){P gg;gg[{q[pos]}]=1;r=br(r,gg);} auto vv=vec(r);used++; if(reduce(vv,true))fail=0;else fail++;}
   printf("type");for(int s:t)printf(" %d",s);printf(" used %d rank %d / %d\n",used,rk,D);fflush(stdout);}
 printf("quotient dim %d\n",D-rk);
 if(n%2==0){int k=n/2;vector<P>u;for(int i=0;i<k;i++)u.push_back(lie({2*i,2*i+1}));
  W s(k);iota(s.begin(),s.end(),0);int r0=0;
  // report symmetrised element first
  {P e=symm(u[0],vector<P>(u.begin()+1,u.end()));auto vv=vec(e);printf("(k-1)-Engel on commutators %s\n",reduce(vv,false)?"NONZERO":"ZERO");}
  int base=rk; do{P e=u[0];for(int i=1;i<k;i++)e=br(e,u[s[i]]);auto vv=vec(e);reduce(vv,true);}while(next_permutation(s.begin()+1,s.end()));
  printf("image of Lie(%d) in K': dim %d of %d\n",k,rk-base,(int)tgamma(k)+0);}
}
