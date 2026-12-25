// Search counterexamples among unit-invariant sets A = {x in Z_N : gcd(x,N) in D}, D a set of proper divisors.
// Reports any d-cube-free such A with d*|A| > (d-1)*N.  Usage: gcdunion d Nmin Nmax
#include <bits/stdc++.h>
using namespace std;
int N,d; vector<char> inA;
// DFS: current subset-sum set (including 0) as bitset
bool dfs(int k, int start, vector<int>& P){
    if(k==d) return true;
    for(int a=start;a<N;a++){
        if(!inA[a]) continue;
        bool ok=true;
        for(int p:P){ if(!inA[(p+a)%N]){ok=false;break;} }
        if(!ok) continue;
        vector<int> Q=P; vector<char> seen(N,0); for(int p:P) seen[p]=1;
        for(int p:P){int q=(p+a)%N; if(!seen[q]){seen[q]=1;Q.push_back(q);}}
        if(dfs(k+1,a,Q)) return true;
    }
    return false;
}
int main(int argc,char**argv){
    d=atoi(argv[1]); int Nmin=atoi(argv[2]), Nmax=atoi(argv[3]);
    for(N=Nmin;N<=Nmax;N++){
        vector<int> divs; for(int g=1;g<N;g++) if(N%g==0) divs.push_back(g);
        int t=divs.size(); vector<int> cnt(t);
        for(int i=0;i<t;i++){ cnt[i]=0; for(int x=1;x<N;x++) if(__gcd(x,N)==divs[i]) cnt[i]++; }
        long found=0, checked=0; int best=0;
        for(long mask=1; mask<(1L<<t); mask++){
            int sz=0; for(int i=0;i<t;i++) if(mask>>i&1) sz+=cnt[i];
            if((long)d*sz <= (long)(d-1)*N) continue;
            inA.assign(N,0);
            for(int x=1;x<N;x++){ int g=__gcd(x,N); int i=lower_bound(divs.begin(),divs.end(),g)-divs.begin(); if(mask>>i&1) inA[x]=1; }
            checked++;
            // since A is unit-invariant, WLOG first chosen element... just do full DFS
            vector<int> P={0};
            if(!dfs(0,1,P)){ found++; printf("COUNTEREXAMPLE d=%d N=%d |A|=%d D:",d,N,sz); for(int i=0;i<t;i++) if(mask>>i&1) printf(" %d",divs[i]); printf("\n"); fflush(stdout);}
        }
        printf("d=%d N=%d divisors=%d checked=%ld found=%ld\n",d,N,t,checked,found); fflush(stdout);
    }
}
