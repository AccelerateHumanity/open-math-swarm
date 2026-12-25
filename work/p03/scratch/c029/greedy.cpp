#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){int K=atoi(v[1]);long n=atol(v[2]);int Q=20000;mt19937_64 r(5);
 uniform_real_distribution<double>U(0,1); vector<double>x(n);vector<vector<int>>A(n);set<pair<double,int>>S;
 auto D=[&](double a,double b){double d=fabs(a-b);return min(d,1-d);};
 for(int i=0;i<n;i++){x[i]=U(r); vector<pair<double,int>>q; if(i){auto it=S.lower_bound({x[i],0});auto a=it,b=it;int m=min(i,2*K);
   if(i<=K){for(auto&p:S)q.push_back({0,p.second});}
   else{int cnt=min(K,i/2);for(int k=0;k<cnt;k++){if(a==S.end())a=S.begin();q.push_back({D(a->first,x[i]),a->second});++a;}
    for(int k=0;k<cnt;k++){if(b==S.begin())b=S.end();--b;q.push_back({D(b->first,x[i]),b->second});}
    sort(q.begin(),q.end());q.erase(unique(q.begin(),q.end()),q.end());if((int)q.size()>K)q.resize(K);}}
   for(auto&p:q){A[i].push_back(p.second);A[p.second].push_back(i);} S.insert({x[i],i});}
 long f=0,st=0,mx=0;for(int q=0;q<Q;q++){int s=r()%n,t=r()%n,k=0;while(s!=t){int b=s;double d=D(x[s],x[t]);for(int u:A[s]){double e=D(x[u],x[t]);if(e<d)d=e,b=u;}if(b==s){f++;break;}s=b;k++;}st+=k;mx=max(mx,(long)k);}
 printf("K=%d n=%ld fail=%.4f steps=%.2f /ln n=%.3f max=%ld\n",K,n,f/(double)Q,st/(double)Q,st/(double)Q/log(n),mx);}
