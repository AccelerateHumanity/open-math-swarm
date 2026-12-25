#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u;
// grp[i]: 0 x-single,1 y-single, >=2 group. enumerates violating paths; stores chord lists; keeps those with few chords
static int m; static const int*lab; static vector<int> g[70]; static vector<vector<int>> out; static int maxc; static size_t cap; static long nodes;
static vector<int> cur; 
static void fin(int len){ if(len>m && out.size()<cap) out.push_back(cur);}
static void go(int v,u vis,u used,int len){ if(out.size()>=cap)return; nodes++;
 for(int d=-1;d<=1;d+=2){int w=v+d; if(w==0)continue; if(w==m+1){fin(len);continue;} if(!(vis>>w&1))go(w,vis|1ull<<w,used,len+1);}
 if((int)cur.size()/2>=maxc)return;
 if(lab[v]==1){cur.push_back(v);cur.push_back(m+1);fin(len+1);cur.pop_back();cur.pop_back();}
 else if(lab[v]>=2&&!(used>>lab[v]&1)) for(int w:g[lab[v]]) if(!(vis>>w&1)){cur.push_back(v);cur.push_back(w); go(w,vis|1ull<<w,used|1ull<<lab[v],len+2);cur.pop_back();cur.pop_back();}
}
extern "C" int viol(int M,const int*l,int mc,int cp,int*buf,int bl){m=M;lab=l;maxc=mc;cap=cp;out.clear();cur.clear();nodes=0;for(auto&a:g)a.clear();for(int i=1;i<=m;i++)if(lab[i]>=2)g[lab[i]].push_back(i);
 if(mc>0)for(int i=1;i<=m;i++)if(lab[i]==0){cur={0,i};go(i,1ull<<i,0,2);} cur.clear(); go(1,2,0,1);
 int p=0,c=0; for(auto&q:out){ if(p+(int)q.size()+1>bl)break; buf[p++]=q.size();for(int z:q)buf[p++]=z;c++;} return c;}
