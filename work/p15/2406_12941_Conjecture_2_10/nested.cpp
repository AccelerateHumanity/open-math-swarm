// all nested schedules with t_i<=T: R(s) and check R(s+e_i)<=R(s); report min ratio
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long ll; typedef double D;
int n,M,T; typedef vector<int> V; map<V,int> id; vector<V> st; 
vector<vector<vector<pair<int,int>>>> tr; // tr[state][t] list (state',w) ; state = up to T+1 newest... 
int gid(const V&v){auto it=id.find(v);if(it!=id.end())return it->second;int k=st.size();id[v]=k;st.push_back(v);return k;}
int main(int c,char**v){n=atoi(v[1]);M=atoi(v[2]);T=atoi(v[3]);
 gid(V());for(size_t s=0;s<st.size();s++){tr.push_back({});V a=st[s];for(int t=0;t<=T&&t<=(int)a.size();t++){V b(a.end()-t,a.end());int oc=0;for(int x:b)oc|=1<<x;int g=0;vector<pair<int,int>>L;for(int x=1;x<=n;x++){g++;if(oc>>x&1)continue;V d=b;d.push_back(x);L.push_back({gid(d),g});g=0;}tr[s].push_back(L);}}
 int S=st.size();fprintf(stderr,"states %d\n",S);
 // level by level map schedule-> value; encode base (T+1)
 unordered_map<ll,ll> R;
 vector<vector<ll>> cur(M+1,vector<ll>(S));cur[0][0]=1;
 for(int m=2;m<=M;m++){R.clear();
 vector<int> sc(m);
 function<void(int,ll)> rec=[&](int i,ll code){if(i==m){ll x=0;for(auto y:cur[m])x+=y;R[code]=x;return;}
  for(int t=0;t<=T&&t<=(i?sc[i-1]+1:0);t++){sc[i]=t;auto&N=cur[i+1];fill(N.begin(),N.end(),0);for(int s=0;s<S;s++)if(cur[i][s]&&t<(int)tr[s].size())for(auto&p:tr[s][t])N[p.first]+=cur[i][s]*p.second;rec(i+1,code*(T+1)+t);}};
 rec(0,0);
 long bad=0,tot=0;double worst=0;ll wc=0;int wi=0;vector<ll>pw(m,1);for(int i=1;i<m;i++)pw[i]=pw[i-1]*(T+1);
 for(auto&kv:R)for(int i=0;i<m;i++){int d=kv.first/pw[m-1-i]%(T+1);if(d==T)continue;auto it=R.find(kv.first+pw[m-1-i]);if(it==R.end()||!kv.second)continue;tot++;double q=(double)it->second/kv.second;if(q>1)bad++;if(q>worst){worst=q;wc=kv.first;wi=i;}}
 printf("n=%d m=%d sched %zu pairs %ld bad %ld worst %.5f at car %d of ",n,m,R.size(),tot,bad,worst,wi+1);for(int i=0;i<m;i++)printf("%d",(int)(wc/pw[m-1-i]%(T+1)));puts("");fflush(stdout);}
}
