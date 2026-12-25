// words = (state of k-1 values) + m new values; first target exactly at the last window (inside the state+new word).
// c[u][a]: #B - #A with order type u of the state and gap vector a of the new values
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int k; vector<int>A,B; int L; map<vector<int>,map<vector<int>,ll>> c;
vector<int> stz(const vector<int>&x){vector<int>r;for(int v:x){int c=1;for(int w:x)c+=w<v;r.push_back(c);}return r;}
void rec(vector<int>&w){ // w standardized 1..len, insertion
  int n=w.size();
  if(n>=k){auto s=stz(vector<int>(w.end()-k,w.end()));bool a=s==A,b=s==B;
    if(a||b){ if(n==L){vector<int>st0(w.begin(),w.begin()+k-1),g(k,0);for(int i=k-1;i<n;i++){int q=0;for(int v:st0)q+=v<w[i];g[q]++;}c[stz(st0)][g]+=b?1:-1;}return;}}
  if(n==L)return;
  for(int r=1;r<=n+1;r++){vector<int>v=w;for(int&x:v)if(x>=r)x++;v.push_back(r);rec(v);}
}
ll C(ll n,ll r){ll z=1;for(ll i=0;i<r;i++)z=z*(n-i)/(i+1);return z;}
int main(int ac,char**av){string s=av[1];k=s.size();for(char ch:s)A.push_back(ch-'0');B=A;rotate(B.begin(),B.end()-1,B.end());
 for(int m=1;m<=atoi(av[2]);m++){c.clear();L=k-1+m;vector<int>w;
  vector<int>p(k-1);iota(p.begin(),p.end(),1);do{w=p;rec(w);}while(next_permutation(p.begin(),p.end()));
  cout<<s<<" m="<<m;
  for(auto&[u,mp]:c){ map<vector<int>,ll> d; ll mn=0,tot=0; for(auto&[a,v]:mp){
      vector<int>b(k,0);while(1){ll q=v;for(int i=0;i<k;i++)q*=C(a[i],b[i]);d[b]+=q;int i=0;while(i<k&&b[i]==a[i])b[i++]=0;if(i==k)break;b[i]++;}}
    int neg=0;for(auto&[b,v]:d){if(v<0)neg++;mn=min(mn,v);}
    // pointwise min for p<=P
    int P=k==3?14:8;ll pm=LLONG_MAX;vector<int>p(k,0);while(1){ll t=0;for(auto&[a,v]:mp){ll q=v;for(int i=0;i<k;i++)q*=C(p[i]+a[i],a[i]);t+=q;}pm=min(pm,t);int i=0;while(i<k&&p[i]==P)p[i++]=0;if(i==k)break;p[i]++;}
    cout<<" |";for(int x:u)cout<<x;cout<<" neg="<<neg<<"/"<<d.size()<<" ptmin="<<pm;}
  cout<<endl;}
}
