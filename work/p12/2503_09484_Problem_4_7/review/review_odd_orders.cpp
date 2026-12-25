// Independent list of the CPET trees with maximum degree 4 and odd order n.
// CPET with n odd needs type (2^{(n-1)/2},1): some vertex v with T-v perfectly matched. Then T plus a new leaf at v
// has a perfect matching, maximum degree <= 5 and at most one vertex of degree 5. Such trees of order n+1 are
// generated from K2 by attaching pendent paths with 2 vertices (see review_even_orders.cpp); deleting a leaf gives T.
// Then the types with 2 parts, 3 parts, and finally all types are tested by cutting edges.
#include <bits/stdc++.h>
using namespace std; typedef vector<vector<int>> A;
string can(int v,int p,const A&a){vector<string>s;for(int w:a[v])if(w!=p)s.push_back(can(w,v,a));sort(s.begin(),s.end());string r="(";for(auto&x:s)r+=x;return r+")";}
string canon(const A&a){int n=a.size();vector<int>d(n),q;vector<char>g(n,0);for(int i=0;i<n;i++){d[i]=a[i].size();if(d[i]<=1)q.push_back(i);}
 int left=n;while(left>2){vector<int>r;for(int v:q){g[v]=1;left--;for(int w:a[v])if(!g[w]&&--d[w]==1)r.push_back(w);}q=r;}
 string b;for(int v:q){string s=can(v,-1,a);if(s>b)b=s;}return b;}
A dec(const string&s){A a;vector<int>st;for(char c:s){if(c=='('){int v=a.size();a.push_back({});if(st.size()){a[v].push_back(st.back());a[st.back()].push_back(v);}st.push_back(v);}else st.pop_back();}return a;}
void types(const A&a,int maxcut,set<vector<int>>&T){int n=a.size();vector<int>p(n,-1),sz(n,1);
 for(int v=1;v<n;v++)p[v]=*min_element(a[v].begin(),a[v].end()); // preorder labels: parent is the smallest neighbour
 vector<int>cut;function<void(int)>go=[&](int from){vector<int>s(n,1),t;vector<char>c(n,0);for(int x:cut)c[x]=1;
  for(int v=n-1;v;v--)if(c[v])t.push_back(s[v]);else s[p[v]]+=s[v];t.push_back(s[0]);sort(t.begin(),t.end());T.insert(t);
  if((int)cut.size()<maxcut)for(int x=from;x<n;x++){cut.push_back(x);go(x+1);cut.pop_back();}};go(1);}
int main(int c,char**w){int N=atoi(w[1]);unordered_set<string>cur={canon(dec("(())"))};
 for(int n=4;n<=N+1;n+=2){unordered_set<string>nx;for(auto&s:cur){A a=dec(s);bool five=false;for(auto&x:a)five|=x.size()==5;
   for(int v=0;v<n-2;v++)if(a[v].size()<4||(a[v].size()==4&&!five)){A b=a;b.push_back({v,n-1});b.push_back({n-2});b[v].push_back(n-2);nx.insert(canon(b));}}
  cur.swap(nx);int m=n-1;int p3=0;for(int i=1;i<=m;i++)for(int j=i;j<=m;j++)if(m-i-j>=j)p3++;
  vector<long>P(m+1,0);P[0]=1;for(int k=1;k<=m;k++)for(int i=k;i<=m;i++)P[i]+=P[i-k];
  unordered_set<string>good;long full=0,spid=0;
  for(auto&s:cur){A a=dec(s);for(int l=0;l<n;l++)if(a[l].size()==1){int u=a[l][0];size_t mx=0;for(int x=0;x<n;x++)if(x!=l)mx=max(mx,a[x].size()-(x==u));if(mx!=4)continue;
    // quick 2-part test, before relabelling
    vector<int>sz(n,1);sz[l]=0;for(int v=n-1;v;v--){int p=*min_element(a[v].begin(),a[v].end());sz[p]+=sz[v];}
    unsigned long seen=0;for(int v=1;v<n;v++)seen|=1ul<<min(sz[v],m-sz[v]);if(__builtin_popcountl(seen>>1)!=m/2)continue;
    A b;for(int x=0;x<n;x++)if(x!=l){b.push_back({});for(int y:a[x])if(y!=l)b.back().push_back(y-(y>l));}good.insert(canon(b));}}
  long s2=good.size(),s3=0;
  for(auto&s:good){A a=dec(s);set<vector<int>>T;types(a,2,T);if((int)T.size()!=1+m/2+p3)continue;s3++;
   types(a,3,T);long p4=0;for(int i=1;i<=m;i++)for(int j=i;j<=m;j++)for(int k=j;k<=m;k++)if(m-i-j-k>=k)p4++;if((long)T.size()!=1+m/2+p3+p4)continue;
   T.clear();types(a,m,T);if((long)T.size()==P[m]){int h=0;for(auto&x:a)h+=x.size()>=3;full++;spid+=h==1;printf("CPET %d %s %s\n",m,h==1?"spider":"NONSPIDER",s.c_str());}}
  printf("n=%d all 2-part types: %ld; all 2,3-part types: %ld; CPET with Delta=4: %ld, of these non-spiders: %ld\n",m,s2,s3,full,full-spid);fflush(stdout);}
}
