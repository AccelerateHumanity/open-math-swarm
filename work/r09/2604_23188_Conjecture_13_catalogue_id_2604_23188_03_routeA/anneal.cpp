// Simulated annealing for sq(w) - F(|w|_a,|w|_b) on long binary words (search for a counterexample).
// usage: anneal seed seconds minlen maxlen minruns
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U;
mt19937_64 R;
int F(int A,int B){return (A+2)/4+(B+2)/4;}
int sq(const vector<char>&w,int stop){ int n=w.size(); static int pre[4096],lc[4096]; pre[0]=0; int t=0;
  for(int i=0;i<=n;i++)lc[i]=0;
  for(int L=0;L<n;L++){ int c=w[L]; pre[L+1]=pre[L]+c; int r=0;
    for(int j=L;j>=1;j--){ lc[j]=(w[j-1]==c)?lc[j-1]+1:0; if(lc[j]>r)r=lc[j]; }
    int M=L+1,P=pre[M]; for(int m=r/2+1;2*m<=M;m++)t+=(P-2*pre[M-m]+pre[M-2*m]==0);
    if(t>stop)return t; }
  return t;}
int runs(const vector<char>&w){int r=1;for(size_t i=1;i<w.size();i++)r+=w[i]!=w[i-1];return r;}
int main(int c,char**v){ int seed=atoi(v[1]);double T=atof(v[2]);int lo=atoi(v[3]),hi=atoi(v[4]),mr=atoi(v[5]);R.seed(seed);
 auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 map<int,pair<int,string>> best; long long it=0; 
 while(el()<T){ int n=lo+R()%(hi-lo+1); vector<char> w; int kind=R()%4;
   while((int)w.size()<n){ // concatenate textures: periodic blocks, long runs, random pieces
     int len=1+R()%(n/2); int p=kind==0?1:1+R()%6; vector<char> b(p); for(auto&x:b)x=R()&1; if(kind==1)for(int i=0;i<len;i++)w.push_back(R()&1); else for(int i=0;i<len;i++)w.push_back(b[i%p]); }
   w.resize(n); int inc=0;
   auto cost=[&](const vector<char>&x,int cap){int B=0;for(char y:x)B+=y;int A=x.size()-B; if(A<4||B<4||runs(x)<mr)return 1<<20; int f=F(A,B); return sq(x,cap+f)-f;};
   int cur=cost(w,1<<19); if(cur>=1<<20)continue; double te=3.0; int steps=6000;
   for(int k=0;k<steps&&el()<T;k++){ te=3.0*pow(0.03,(double)k/steps); it++; auto x=w; int m=x.size(),op=R()%7,i=R()%m;
     if(op==0)x[i]^=1; else if(op==1){int j=R()%m;swap(x[i],x[j]);}
     else if(op==2){ if(m<hi)x.insert(x.begin()+i,x[i]); }
     else if(op==3){ if(m>lo)x.erase(x.begin()+i); }
     else if(op==4){ int j=R()%m;if(i>j)swap(i,j);reverse(x.begin()+i,x.begin()+j+1);}
     else if(op==5){ int j=R()%m;char y=x[i];x.erase(x.begin()+i);x.insert(x.begin()+j,y);}
     else { int l=1+R()%12; char y=R()&1; for(int q=i;q<min(m,i+l);q++)x[q]=y; }
     int thr=cur+(int)floor(-te*log((R()%1000000+1)/1000001.0)); int nc=cost(x,thr); if(nc<=thr){cur=nc;w.swap(x);
       int r=min(runs(w),20); auto f=best.find(r); if(f==best.end()||cur<f->second.first){string s;for(char y:w)s+=char('a'+y);best[r]={cur,s};}
       if(cur<0){string s;for(char y:w)s+=char('a'+y);printf("COUNTEREXAMPLE %d %s\n",cur,s.c_str());fflush(stdout);return 0;} } } }
 printf("seed %d n in [%d,%d], runs>=%d, evaluations %lld\n",seed,lo,hi,mr,it);
 for(auto&p:best){ string e; auto&s=p.second.second; for(size_t i=0;i<s.size();){size_t j=i;while(j<s.size()&&s[j]==s[i])j++; e+=s[i]+to_string(j-i)+" ";i=j;} printf("  runs %d%s excess %d  %s\n",p.first,p.first==20?"+":"",p.second.first,e.c_str());}
}
