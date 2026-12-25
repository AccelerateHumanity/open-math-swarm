// B_psi (greedy=0) and G_psi (greedy=1) barrycades: rows built until partial sum exceeds X; count integers <=X never covered
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int c,char**v){int g=atoi(v[1]); ll X=atoll(v[2]); vector<char>S(X+2*X/1+10,0); // covered marks (only <=X matter but allow overflow region)
 ll L=S.size(); auto in=[&](ll x){return x<L && S[x];};
 vector<ll>firsts; int r=0;
 while(true){ r++; static vector<char>used(X+10,0); vector<ll>touched; ll s=0,lo=1; vector<ll>P; bool first=true;
   auto U=[&](ll x)->bool{return x<(ll)used.size()&&used[x];};
   while(s<=X){ while(U(lo))lo++; ll K=lo;
     if(g && !first && !in(s+K)){used[K]=1;touched.push_back(K);s+=K;P.push_back(s);continue;}
     ll Kp=1; while(Kp==K||U(Kp)||in(s+Kp)||in(s+Kp+K))Kp++;
     if(Kp>=(ll)used.size()||K>=(ll)used.size()){puts("overflow");return 1;}
     if(first){firsts.push_back(Kp); if(Kp>X/2)goto done;} first=false;
     used[Kp]=1;used[K]=1;touched.push_back(Kp);touched.push_back(K);s+=Kp;P.push_back(s);s+=K;P.push_back(s);}
   for(ll p:P) if(p<L)S[p]=1; for(ll t:touched)used[t]=0;
 }
 done:
 printf("%s rows=%d first terms:",g?"Gpsi":"Bpsi",r);for(int i=0;i<12&&i<(int)firsts.size();i++)printf(" %lld",firsts[i]);puts("");
 ll cnt=0,nx=100; vector<ll>miss; for(ll x=1;x<=X;x++){ if(!S[x]){cnt++; if(miss.size()<20)miss.push_back(x);} if(x==nx){printf("  missed<=%lld: %lld  ratio/sqrt %.3f  ratio/log %.3f\n",x,cnt,cnt/sqrt((double)x),cnt/log((double)x));nx*=10;}}
 printf("  first missed:");for(ll m:miss)printf(" %lld",m);puts("");
 // first terms growth
 int n=firsts.size(); printf("  a_n/n^2 at n=%d: %.3f\n",n-1,(double)firsts[n-2]/((double)(n-1)*(n-1)));
}
