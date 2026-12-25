// Literal machines: count t in S_n with s(SC(t)) = id, 23 adjacent in 231, stack read top to bottom.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
bool vinc(const V&w){for(size_t i=0;i+2<w.size();i++)if(w[i]<w[i+1])for(size_t k=i+2;k<w.size();k++)if(w[k]<w[i])return true;return false;}
bool c21(const V&w){for(size_t i=0;i<w.size();i++)for(size_t k=i+1;k<w.size();k++)if(w[k]<w[i])return true;return false;}
template<class F>V run(const V&t,F bad){V out,st;for(int x:t){while(!st.empty()){V w{x};w.insert(w.end(),st.rbegin(),st.rend());if(!bad(w))break;out.push_back(st.back());st.pop_back();}st.push_back(x);}
 out.insert(out.end(),st.rbegin(),st.rend());return out;}
int main(){for(V t:{V{2,5,3,1,4},V{2,4,1,3}}){for(int x:run(t,vinc))printf("%d",x);puts("");}
 for(int n=1;n<=10;n++){V t(n);iota(t.begin(),t.end(),1);long c=0;do{V r=run(run(t,vinc),c21);c+=is_sorted(r.begin(),r.end());}while(next_permutation(t.begin(),t.end()));printf("%d %ld\n",n,c);fflush(stdout);}}
