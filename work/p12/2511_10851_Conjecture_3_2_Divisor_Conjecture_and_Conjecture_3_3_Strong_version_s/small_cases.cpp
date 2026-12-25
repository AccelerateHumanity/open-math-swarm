// Exact minimal heights for small-case n-divisor covers.
#include <cstdlib>
#include <cmath>
//
//  free_k(n)  = min over sets A of at most k positive integers with the
//               n-divisor property of max(A).
//  diff22(n)  = min over S={s1,s2}, T={t1,t2} (t_i >= 0, as the source paper
//               itself uses 0) with A = S - T having the n-divisor property,
//               of max(S union T).   (A has at most 4 elements.)
//
// The point of the comparison: 2+2 numbers give 4 differences.  Does a
// difference set behave like 4 free numbers (free_4, the counting optimum)
// or like 2 free numbers (free_2, the "T = {0}" construction)?
//
// Reduction used: every i <= n divides i*floor(n/i), which lies in (n/2, n].
// So the n-divisor property is equivalent to covering M(n) = (n/2, n] only.
// For a fixed assignment of M(n) to the elements of A, the cheapest choice of
// an element is the lcm of the integers assigned to it (free case), or the
// least positive CRT solution (difference case).

#include <cstdio>
#include <vector>
#include <algorithm>
#include <numeric>
using namespace std;
typedef long long ll;
typedef __int128 lll;

ll gcdll(ll a, ll b){ while(b){ ll t=a%b; a=b; b=t; } return a; }
ll lcmll(ll a, ll b){ return a/gcdll(a,b)*b; }

// least positive x with x = 0 mod L1 and x = -d mod L2 ; 0 if none
ll crt_pair(ll L1, ll L2, ll d){
    // x = L1*k, need L1*k = -d (mod L2)
    ll g = gcdll(L1, L2);
    ll r = ((-d) % L2 + L2) % L2;
    if (r % g) return 0;
    ll M2 = L2/g, A = (L1/g) % M2, R = (r/g) % M2;
    if (M2 == 1) { return L1; }                 // k = 0 -> x = 0 not positive
    // solve A*k = R (mod M2), gcd(A,M2)=1
    // extended euclid
    ll a0=A%M2, m=M2, x0=1, x1=0, aa=a0, mm=m;
    while(mm){ ll q=aa/mm; ll t=aa-q*mm; aa=mm; mm=t; t=x0-q*x1; x0=x1; x1=t; }
    // aa == gcd == 1, x0 is inverse of A mod M2 (possibly negative)
    ll inv = ((x0 % M2) + M2) % M2;
    ll k = (lll)inv * R % M2;
    if (k == 0) k = M2;                          // need x > 0
    return (ll)((lll)L1 * k);
}

int main(int argc, char** argv){
    int nmax = atoi(argv[1]);
    int D = atoi(argv[2]);
    printf("  n  |M|      free2      free4     diff22   log(diff)/log(free4)  log(diff)/log(free2)\n");
    for (int n = 4; n <= nmax; n++){
        vector<ll> M;
        for (int i = n/2 + 1; i <= n; i++) M.push_back(i);
        int t = M.size();
        // free_k by enumeration
        ll free2 = -1, free4 = -1;
        for (int k : {2,4}){
            ll best = -1;
            ll total = 1; for (int i=0;i<t;i++) total *= k;
            for (ll code = 0; code < total; code++){
                ll c = code; ll L[4] = {1,1,1,1};
                for (int i=0;i<t;i++){ int g = c % k; c /= k; L[g] = lcmll(L[g], M[i]); }
                ll mx = 0; for (int g=0; g<k; g++) mx = max(mx, L[g]);
                if (best < 0 || mx < best) best = mx;
            }
            if (k==2) free2 = best; else free4 = best;
        }
        // diff 2x2
        ll bestd = -1;
        ll total = 1; for (int i=0;i<t;i++) total *= 4;
        for (ll code = 0; code < total; code++){
            ll c = code; ll L[4] = {1,1,1,1};
            for (int i=0;i<t;i++){ int g = c % 4; c /= 4; L[g] = lcmll(L[g], M[i]); }
            for (ll d = 0; d <= D; d++){
                ll a, b;
                if (d == 0){ if (L[1] != 1 || L[3] != 1) continue; a = L[0]; b = L[2]; }
                else { a = crt_pair(L[0], L[1], d); if (!a) continue;
                       b = crt_pair(L[2], L[3], d); if (!b) continue; }
                ll H = max(a,b) + d;
                if (bestd < 0 || H < bestd) bestd = H;
            }
        }
        printf("%3d %3d %10lld %10lld %10lld      %8.4f              %8.4f\n",
               n, t, free2, free4, bestd,
               log((double)bestd)/log((double)free4),
               log((double)bestd)/log((double)free2));
        fflush(stdout);
    }
    return 0;
}
