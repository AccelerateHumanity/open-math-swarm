// Independent check that no CPET tree with maximum degree 4 has even order n <= 24.
// CPET with n even needs type (2^{n/2}), i.e. a perfect matching. In a tree with a perfect matching a deepest
// leaf's neighbour has degree 2 (n > 2), so removing both leaves a smaller such tree: all of them (max degree <= 4)
// arise from K2 by repeatedly attaching a pendent path with 2 vertices to a vertex.
// Then: test every 2-part type, then every 3-part type, by cutting 1 or 2 edges; then, if any survive, all types.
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
int main(){unordered_set<string>cur={canon(dec("(())"))};
 for(int n=4;n<=24;n+=2){unordered_set<string>nx;for(auto&s:cur){A a=dec(s);for(int v=0;v<n-2;v++)if(a[v].size()<4){A b=a;b.push_back({v,n-1});b.push_back({n-2});b[v].push_back(n-2);nx.insert(canon(b));}}
  cur.swap(nx);long d4=0,s2=0,s3=0,full=0;int p3=0;for(int i=1;i<=n;i++)for(int j=i;j<=n;j++)if(n-i-j>=j)p3++;
  vector<long>P(n+1,0);P[0]=1;for(int k=1;k<=n;k++)for(int i=k;i<=n;i++)P[i]+=P[i-k];
  for(auto&s:cur){A a=dec(s);size_t m=0;for(auto&x:a)m=max(m,x.size());if(m!=4)continue;d4++;
   set<vector<int>>T;types(a,1,T);if((int)T.size()!=1+n/2)continue;s2++;types(a,2,T);if((int)T.size()!=1+n/2+p3)continue;s3++;
   T.clear();types(a,n,T);if((long)T.size()==P[n]){full++;printf("CPET %d %s\n",n,s.c_str());}}
  printf("n=%d trees with perfect matching, Delta<=4: %zu; Delta=4: %ld; all 2-part types: %ld; all 2,3-part types: %ld; CPET: %ld\n",n,cur.size(),d4,s2,s3,full);fflush(stdout);}
}
