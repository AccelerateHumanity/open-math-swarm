// Exhaustive search for CPET trees with maximum degree 4 on n vertices.
// Trees: Beyer-Hedetniemi rooted level sequences, kept when rooted at a centroid
// (two centroids: both rootings may be listed; survivors are deduplicated by canonical form).
// Filter: all types with 2, 3, 4 parts, found by trying every set of 1, 2, 3 cut edges.
// Survivors: all 2^(n-1) edge subsets are tried and the set of types is counted against p(n).
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U;
int n,par[40],sz[40],dg[40]; vector<int> L;
string canon(int v,int p,vector<vector<int>>&a){vector<string>s;for(int w:a[v])if(w!=p)s.push_back(canon(w,v,a));sort(s.begin(),s.end());string r="(";for(auto&x:s)r+=x;return r+")";}
int p2,p3,p4; long long P[60];
bool filt(){
  U seen=0; for(int v=1;v<n;v++) seen|=1ull<<min(sz[v],n-sz[v]);
  if(__builtin_popcountll(seen)!=p2) return false;
  int s[40];
  auto parts=[&](int*c,int k,int*o){ // c increasing indices (preorder), cut above each
    o[0]=n; for(int i=0;i<k;i++)o[i+1]=sz[c[i]];
    for(int i=k-1;i>=0;i--){int a=0;for(int j=i-1;j>=0;j--)if(c[i]<c[j]+sz[c[j]]){a=j+1;break;} o[a]-=sz[c[i]];}
    sort(o,o+k+1);};
  static bitset<1600> b3; b3.reset(); int c[3],o[4];
  for(c[0]=1;c[0]<n;c[0]++)for(c[1]=c[0]+1;c[1]<n;c[1]++){parts(c,2,o);b3[o[0]*40+o[1]]=1;}
  if((int)b3.count()!=p3) return false;
  static bitset<64000> b4; b4.reset();
  for(c[0]=1;c[0]<n;c[0]++)for(c[1]=c[0]+1;c[1]<n;c[1]++)for(c[2]=c[1]+1;c[2]<n;c[2]++){parts(c,3,o);b4[(o[0]*40+o[1])*40+o[2]]=1;}
  return (int)b4.count()==p4;
}
U H[40];
size_t full(){ // number of types realised
  unordered_set<U> S; 
  for(U m=0;m<(1ull<<(n-1));m++){int s[40];for(int i=0;i<n;i++)s[i]=1;U h=0;
    for(int v=n-1;v>=1;v--){if(m>>(v-1)&1)h+=H[s[v]];else s[par[v]]+=s[v];} h+=H[s[0]]; S.insert(h);}
  return S.size();
}
int cntk(int m,int k,int mx){if(k==0)return m==0;int r=0;for(int i=1;i<=min(m,mx);i++)r+=cntk(m-i,k-1,i);return r;}
int main(int c,char**v){ n=atoi(v[1]); mt19937_64 R(7);for(auto&h:H)h=R();
  P[0]=1;for(int k=1;k<=n;k++)for(int i=k;i<=n;i++)P[i]+=P[i-k];
  p2=cntk(n,2,n);p3=cntk(n,3,n);p4=cntk(n,4,n);
  L.resize(n);for(int i=0;i<n;i++)L[i]=i; long long tot=0,d4=0,sv=0;set<string> D;int good=0;
  while(1){
    int last[40];bool ok=true;fill(dg,dg+n,0);
    for(int i=0;i<n;i++){sz[i]=1;last[L[i]]=i;if(i){par[i]=last[L[i]-1];dg[i]++;dg[par[i]]++;}}
    for(int i=n-1;i;i--)sz[par[i]]+=sz[i];
    for(int i=1;i<n&&ok;i++)if(par[i]==0&&2*sz[i]>n)ok=false;
    if(ok){tot++; if(*max_element(dg,dg+n)==4){d4++; if(filt()){sv++;
      vector<vector<int>>a(n);for(int i=1;i<n;i++){a[i].push_back(par[i]);a[par[i]].push_back(i);}
      string best;for(int r=0;r<n;r++){string s=canon(r,-1,a);if(s>best)best=s;}
      if(D.insert(best).second){size_t t=full(); if((long long)t==P[n]){good++;int b=0;for(int i=0;i<n;i++)b+=dg[i]>=3;
        printf("CPET n=%d %s parents:",n,b==1?"spider":"NONSPIDER");for(int i=1;i<n;i++)printf(" %d",par[i]);puts("");fflush(stdout);}}
    }}}
    int p=n-1;while(p>0&&L[p]==1)p--; if(p<=0)break;
    int q=p-1;while(L[q]!=L[p]-1)q--; for(int i=p;i<n;i++)L[i]=L[i-(p-q)];
  }
  printf("n=%d centroid-rooted trees=%lld (bicentral ones twice or once), Delta=4: %lld, passing 2-4 part filter (with repeats): %lld, distinct %zu, CPET: %d, p(n)=%lld\n",n,tot,d4,sv,D.size(),good,P[n]);
}
