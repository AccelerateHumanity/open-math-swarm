// simulated annealing on run-length words: minimise Na+Nb-F (mode 0), sq-(Na+Nb) (mode 1), sq-F (mode 2)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int A,B,Na,Nb,F,sq;
void ev(const string&s,bool cnt){int n=s.size(); vector<int>P(n+1,0); vector<u64>H(n+1,0),pw(n+1,1); for(int i=0;i<n;i++){P[i+1]=P[i]+(s[i]=='a');H[i+1]=H[i]*1000003ULL+s[i]*7919ULL;pw[i+1]=pw[i]*1000003ULL;}
 A=P[n];B=n-A; vector<char> ta(n+1,0),tb(n+1,0); sq=0; vector<u64> h; for(int m=1;2*m<=n;m++){h.clear(); for(int i=0;i+2*m<=n;i++) if(P[i+2*m]-2*P[i+m]+P[i]==0){int a=P[i+m]-P[i]; ta[a]=1; tb[m-a]=1; if(cnt)h.push_back(H[i+2*m]-H[i]*pw[2*m]);} if(cnt){sort(h.begin(),h.end()); sq+=unique(h.begin(),h.end())-h.begin();}}
 Na=Nb=0; for(int t=1;t<=n;t++){Na+=ta[t];Nb+=tb[t];} F=(A+2)/4+(B+2)/4;}
int main(int c,char**v){int n=atoi(v[1]),mode=atoi(v[2]),it=atoi(v[3]);mt19937 r(atoi(v[4])); int best=999;
 for(int rs=0;rs<40;rs++){ string s; int per=1+r()%8; char ch='a'; while((int)s.size()<n){int k=1+r()%(2*per); s+=string(k,ch); ch^=3;} s.resize(n);
  auto cost=[&](const string&s){ev(s,mode>0); if(A<4||B<4)return 999; return mode==0?Na+Nb-F:mode==1?sq-Na-Nb:sq-F;};
  int cur=cost(s); for(int k=0;k<it;k++){ string t=s; int o=r()%5,i=r()%n,j=r()%n; if(o==0)t[i]^=3; else if(o==1)swap(t[i],t[j]); else if(o==2){char x=t[i];t.erase(i,1);t.insert(r()%n,1,r()%2?x:(char)(x^3));} else if(o==3){char x=t[i];t.erase(i,1);t.insert(j%n,1,t[min(j,n-2)]);} else {int l=1+r()%6;i=r()%(n-l);for(int q=i;q<i+l;q++)t[q]=t[i];}
   int d=cost(t); double T=0.6*(1-k/(double)it)+0.05; if(d<=cur||exp((cur-d)/T)*4294967296.0>r()){s=t;cur=d;} if(cur<best){best=cur;cost(s);ev(s,true);printf("n=%d mode=%d best=%d %s A=%d B=%d Na=%d Nb=%d F=%d sq=%d\n",n,mode,best,s.c_str(),A,B,Na,Nb,F,sq);fflush(stdout);} } }
}
