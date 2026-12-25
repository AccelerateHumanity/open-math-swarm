// hereditary solutions: every prefix (standardised) of pi solved by the restriction. count per pi by carrying the solution set along the tree of prefixes
#include <bits/stdc++.h>
using namespace std;typedef vector<int> V;int M;vector<long> mn,ze,N;vector<double> su;vector<V> amin;
bool lastbad(const V&s,int k){int c=s[k];int H=1e9,Hp=-1,L=-1,Lp=-1;for(int i=k-1;i>=0;i--){int x=s[i];if(x<c){if(L<x){if(L>=0&&Hp>=0&&Lp<Hp)return true;L=x;Lp=i;}}else if(x<H){H=x;Hp=i;}}return false;}
bool extend(const V&s,int c,int side,V&t){int k=(s.size()+1)/2;int C=2*c-1;if(c==1&&side==0)return false;if(c==k+1&&side==1)return false;int E=2*(c-1);t.clear();for(int x:s){if(x<E)t.push_back(x);else if(x>E)t.push_back(x+2);else t.push_back(side==0?C+1:C-1);}t.push_back(side==0?C-1:C+1);if(lastbad(t,t.size()-1))return false;t.push_back(C);return !lastbad(t,t.size()-1);}
void rec(const V&p,const vector<V>&S){int k=p.size();N[k]++;su[k]+=S.size();if((long)S.size()<mn[k]){mn[k]=S.size();amin[k]=p;}if(S.empty()){ze[k]++;return;}if(k==M)return;
 for(int c=1;c<=k+1;c++){V q;for(int x:p)q.push_back(x>=c?x+1:x);q.push_back(c);vector<V>T;V t;for(auto&s:S)for(int d=0;d<2;d++)if(extend(s,c,d,t))T.push_back(t);rec(q,T);}}
int main(int a,char**v){M=atoi(v[1]);mn.assign(M+1,1e9);ze.assign(M+1,0);N=ze;su.assign(M+1,0);amin.resize(M+1);rec({1},{{1}});for(int k=1;k<=M;k++){printf("m=%d N=%ld zero=%ld min=%ld avg=%.2f argmin:",k,N[k],ze[k],mn[k],su[k]/N[k]);for(int x:amin[k])printf(" %d",x);puts("");}}
