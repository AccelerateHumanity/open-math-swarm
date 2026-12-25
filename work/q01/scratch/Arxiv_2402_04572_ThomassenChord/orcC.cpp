#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u;
static int n; static const int*lab; static vector<int> g[70]; static vector<vector<int>> out; static int maxc; static size_t cap; static vector<int> cur; static int st;
static void go(int v,u vis,u used,int len){ if(out.size()>=cap)return;
 for(int d=1;d<=n-1;d+=n-2){int w=(v+d)%n; if(w==st){ if(len>n&&out.size()<cap)out.push_back(cur);continue;} if(!(vis>>w&1))go(w,vis|1ull<<w,used,len+1);}
 if((int)cur.size()/2>=maxc)return;
 if(!(used>>lab[v]&1)) for(int w:g[lab[v]]) if(!(vis>>w&1)){cur.push_back(v);cur.push_back(w);go(w,vis|1ull<<w,used|1ull<<lab[v],len+2);cur.pop_back();cur.pop_back();}
}
// lab[i] in 0..63, classes; cyclic vertices 0..n-1
extern "C" int violC(int N,const int*l,int mc,int cp,int*buf,int bl){n=N;lab=l;maxc=mc;cap=cp;out.clear();for(auto&a:g)a.clear();for(int i=0;i<n;i++)g[lab[i]].push_back(i);
 for(int s=0;s<n;s++)for(int w:g[lab[s]])if(w!=s){st=s;cur={s,w};go(w,1ull<<s|1ull<<w,1ull<<lab[s],3);}
 int p=0,c=0;for(auto&q:out){if(p+(int)q.size()+1>bl)break;buf[p++]=q.size();for(int z:q)buf[p++]=z;c++;}return c;}
