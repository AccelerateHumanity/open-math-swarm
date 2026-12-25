// Search for d-diagonal-coherent codes of optimal dimension (Problem 6.30 of arXiv 2610.33676).
// For each m, d: k2 = k2(m, ceil(d/2)); kappa = kappa(2m, d) computed by exhaustive search;
// Kcon = max over [m,k2,>=t] codes D of the max dimension of a [2m,*,>=d] code containing iota(D).
#include <bits/stdc++.h>
using namespace std;
typedef vector<uint8_t> BS;
int N; // length
long long nodes; long long LIM=-1; bool hit=false;
// exists code of dimension dim(C)+r containing C, all of whose new elements lie in A
bool ext(vector<int>& C, BS& A, int r, vector<int>* out) {
    if (r == 0) { if (out) *out = C; return true; }
    long long cnt = 0; for (int x = 0; x < (1 << N); x++) cnt += A[x];
    if (cnt < (long long)C.size() * ((1LL << r) - 1)) return false;
    nodes++; if (LIM>0 && nodes>LIM) { hit=true; return false; }
    int v = -1; for (int x = 0; x < (1 << N); x++) if (A[x]) { v = x; break; }
    // branch 1: include v
    {
        BS A2(1 << N, 0);
        for (int x = 0; x < (1 << N); x++) A2[x] = A[x] & A[x ^ v];
        vector<int> C2 = C; for (int c : C) C2.push_back(c ^ v);
        if (ext(C2, A2, r - 1, out)) return true;
    }
    // branch 2: exclude coset v+C
    BS A3 = A; for (int c : C) A3[c ^ v] = 0;
    return ext(C, A3, r, out);
}
BS allowed(const vector<int>& C, int d) {
    BS A(1 << N, 0);
    for (int x = 0; x < (1 << N); x++) {
        bool ok = true;
        for (int c : C) if (__builtin_popcount(x ^ c) < d) { ok = false; break; }
        A[x] = ok;
    }
    return A;
}
int maxdim(vector<int> C, int d, int lo) { // largest dim >= lo (assumes lo achievable)
    int k0 = __builtin_ctz(C.size());
    int best = k0;
    BS A = allowed(C, d);
    for (int r = max(1, lo - k0); ; r++) { if (ext(C, A, r, nullptr)) best = k0 + r; else break; }
    return best;
}
// enumerate all subspaces of dim dim(C)+r containing C, in A
void enumall(vector<int>& C, BS& A, int r, vector<vector<int>>& res) {
    if (r == 0) { res.push_back(C); return; }
    long long cnt = 0; for (int x = 0; x < (1 << N); x++) cnt += A[x];
    if (cnt < (long long)C.size() * ((1LL << r) - 1)) return;
    int v = -1; for (int x = 0; x < (1 << N); x++) if (A[x]) { v = x; break; }
    {
        BS A2(1 << N, 0);
        for (int x = 0; x < (1 << N); x++) A2[x] = A[x] & A[x ^ v];
        vector<int> C2 = C; for (int c : C) C2.push_back(c ^ v);
        enumall(C2, A2, r - 1, res);
    }
    BS A3 = A; for (int c : C) A3[c ^ v] = 0;
    enumall(C, A3, r, res);
}
int main(int argc, char** argv) {
    int mmax = atoi(argv[1]);
    for (int m = atoi(argv[3]); m <= mmax; m++) {
        for (int d = 5; d <= 2 * m - 3; d++) {
            int t = (d + 1) / 2;
            N = m;
            int k2 = maxdim({0}, t, 0);
            vector<vector<int>> Ds; { vector<int> C0 = {0}; BS A = allowed(C0, t); enumall(C0, A, k2, Ds); }
            // canonical dedupe under S_m (sorted list of masks after perm, minimal)
            set<vector<int>> canon; vector<vector<int>> reps;
            vector<int> perm(m);
            for (auto& D : Ds) {
                vector<int> best; iota(perm.begin(), perm.end(), 0);
                do {
                    vector<int> im; for (int x : D) { int y = 0; for (int i = 0; i < m; i++) if (x >> i & 1) y |= 1 << perm[i]; im.push_back(y); }
                    sort(im.begin(), im.end()); if (best.empty() || im < best) best = im;
                } while (next_permutation(perm.begin(), perm.end()));
                if (canon.insert(best).second) reps.push_back(D);
            }
            N = 2 * m;
            int Kcon = 0; vector<int> bestcode;
            for (auto& D : reps) {
                vector<int> B; for (int x : D) B.push_back(x | (x << m));
                int K = maxdim(B, d, max(Kcon, k2));
                if (K > Kcon) Kcon = K;
            }
            // kappa: check whether a code of dim Kcon+1 exists
            vector<int> C0 = {0}; BS A = allowed(C0, d);
            nodes = 0; LIM = atoll(argv[2]); hit=false;
            bool more = ext(C0, A, Kcon + 1, nullptr);
            printf("m=%d d=%d t=%d k2=%d #D=%zu reps=%zu Kcon=%d kappa%s%d %s\n", m, d, t, k2, Ds.size(), reps.size(), Kcon,
                   more ? ">=" : "=", more ? Kcon + 1 : Kcon, more ? "*** COUNTEREXAMPLE ***" : (hit?"(kappa search hit limit)":"")); LIM=-1;
            fflush(stdout);
        }
    }
}
