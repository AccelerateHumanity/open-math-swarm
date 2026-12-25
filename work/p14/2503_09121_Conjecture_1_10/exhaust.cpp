// Exhaustive search for counterexamples to Conjecture 1.10 of arXiv:2503.09121.
// All A,B subset of [0,N) with min A = min B = 0 (translation invariance), 1<=|B|<=|A|.
// delta := |A|+|B|-1 - min_R |A +_R B| = maxF - k, k = |A+B|-(|A|+|B|-1),
// where maxF = max |F|, F subset A+B, |F cap (A+b)| <= D for all b in B.
// Counterexample iff delta >= floor(5D/2)+1, i.e. maxF >= k + floor(5D/2) + 1 =: T.
// Necessary filters (each provable): for any b,b' in B, |F| <= 2D + |A+B| - |A+{b,b'}|,
// so a counterexample needs |A+{b,b'}| <= |A+B| + 2D - T for all pairs; similarly
// |F| <= D + |A+B| - |A| gives a single-row filter.
// Survivors are decided exactly by DFS over the sums.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int N, D;
int nS; int S[64]; // sums
vector<int> rowsOf[64]; // row indices containing sum
int cap[64];
int best, T;
long long nodes;
bool dfs(int idx, int chosen){
    nodes++;
    if (chosen >= T) return true;
    if (chosen + (nS - idx) < T) return false;
    // upper bound: count of remaining sums whose rows all have capacity
    int ub = chosen;
    for (int t = idx; t < nS; t++){ bool ok = true; for (int r : rowsOf[t]) if (cap[r] <= 0){ok=false;break;} if(ok) ub++; }
    if (ub < T) return false;
    // choose sum idx
    bool ok = true; for (int r : rowsOf[idx]) if (cap[r] <= 0){ok=false;break;}
    if (ok){
        for (int r : rowsOf[idx]) cap[r]--;
        bool res = dfs(idx+1, chosen+1);
        for (int r : rowsOf[idx]) cap[r]++;
        if (res) return true;
    }
    return dfs(idx+1, chosen);
}
int main(int argc, char** argv){
    N = atoi(argv[1]); D = atoi(argv[2]);
    int F5 = (5*D)/2 + (argc>3 ? atoi(argv[3]) : 0);
    u64 full = (1ULL<<N);
    long long surv = 0, pairs = 0, cex = 0;
    vector<u64> diffs(full, 0);
    for (u64 B = 1; B < full; B += 2){
        u64 df = 0;
        for (int i = 0; i < N; i++) if (B>>i&1) for (int j = i+1; j < N; j++) if (B>>j&1) df |= 1ULL<<(j-i);
        diffs[B] = df;
    }
    for (u64 A = 1; A < full; A += 2){
        int m = __builtin_popcountll(A);
        int pa[64]; for (int d = 1; d < N; d++) pa[d] = __builtin_popcountll(A | (A<<d));
        vector<int> Ael; for (int i=0;i<N;i++) if (A>>i&1) Ael.push_back(i);
        for (u64 B = 1; B < full; B += 2){
            int n = __builtin_popcountll(B);
            if (n > m) continue;
            // single row filter: maxF <= D + |A+B| - m ; need >= k+F5+1 => D + |A+B| - m >= |A+B| - m - n + 1 + F5 + 1
            if (D + n - 1 < F5 + 1) continue;
            // compute A+B
            u64 sum = 0; for (int i=0;i<N;i++) if (B>>i&1) sum |= A<<i;
            int sz = __builtin_popcountll(sum);
            int k = sz - (m+n-1);
            int TT = k + F5 + 1;
            // pair filter: need pa[d] <= sz + 2D - TT for all d in diffs(B)
            int lim = sz + 2*D - TT;
            u64 df = diffs[B]; bool bad = false;
            while (df){ int d = __builtin_ctzll(df); df &= df-1; if (pa[d] > lim){bad=true;break;} }
            if (bad) continue;
            if (m > lim) continue; // single row as well
            surv++;
            // exact DFS
            nS = 0; int idxOf[128];
            for (int s = 0; s < 2*N; s++) if (sum>>s&1){ idxOf[s]=nS; S[nS]=s; rowsOf[nS].clear(); nS++; }
            int ri = 0;
            for (int i=0;i<N;i++) if (B>>i&1){ for (int a : Ael) rowsOf[idxOf[a+i]].push_back(ri); cap[ri]=D; ri++; }
            T = TT;
            if (dfs(0,0)){ cex++; if (cex<=3 || getenv("ALLCEX")) printf("CEX A=%llx B=%llx m=%d n=%d\n", A, B, m, n); fflush(stdout); }
        }
    }
    printf("N=%d D=%d survivors=%lld counterexamples=%lld nodes=%lld\n", N, D, surv, cex, nodes);
}
