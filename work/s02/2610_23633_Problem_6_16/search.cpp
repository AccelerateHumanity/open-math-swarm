// Exhaustive search for Problem 6.16 (arXiv 2610.23633) in the case m = 2:
// q pairwise "compatible" Baer sublines B_0..B_{q-1} of PG(2,q^2) such that
//  (a) B_j is disjoint from the line l_i spanned by B_i (i != j),
//  (b) no line contains points of three distinct B_i.
// These are exactly the [(2,...,2),3]_{q^2/q} MSRD systems with q blocks
// (see writeup.md for the equivalence).
// Usage: ./search p e   (Q = p^e, q = p^(e/2))
#include <bits/stdc++.h>
using namespace std;
int p, e, Q, q;
vector<vector<int>> MUL, ADD;
vector<int> NEG, INV;
int fpow(int a, long long k) { int r = 1; while (k) { if (k & 1) r = MUL[r][a]; a = MUL[a][a]; k >>= 1; } return r; }
// elements: integers base p, coefficient vectors of polynomials mod f
vector<int> fpoly; // monic degree e, coefficients f[0..e-1] (x^e = -sum f_i x^i)
int padd(int a, int b) { int r = 0, m = 1; for (int i = 0; i < e; i++) { r += ((a % p + b % p) % p) * m; a /= p; b /= p; m *= p; } return r; }
vector<int> tovec(int a) { vector<int> v(e); for (int i = 0; i < e; i++) { v[i] = a % p; a /= p; } return v; }
int fromvec(const vector<int>& v) { int r = 0, m = 1; for (int i = 0; i < e; i++) { r += v[i] * m; m *= p; } return r; }
int pmul(int a, int b) {
  vector<int> A = tovec(a), B = tovec(b), C(2 * e, 0);
  for (int i = 0; i < e; i++) for (int j = 0; j < e; j++) C[i + j] = (C[i + j] + A[i] * B[j]) % p;
  for (int d = 2 * e - 2; d >= e; d--) { int c = C[d]; if (!c) continue; C[d] = 0; for (int i = 0; i < e; i++) C[d - e + i] = ((C[d - e + i] - c * fpoly[i]) % p + p) % p; }
  C.resize(e); return fromvec(C);
}
bool buildField() {
  // try all monic polys, check that x generates multiplicative group of order Q-1
  int tot = 1; for (int i = 0; i < e; i++) tot *= p;
  for (int code = 0; code < tot; code++) {
    fpoly.assign(e, 0); int c = code; for (int i = 0; i < e; i++) { fpoly[i] = c % p; c /= p; }
    if (fpoly[0] == 0) continue;
    int x = (e == 1) ? 0 : p; // element "x"
    if (e == 1) continue;
    int r = 1, ord = 0; bool ok = true;
    for (int k = 1; k <= Q - 1; k++) { r = pmul(r, x); if (r == 1) { ord = k; break; } if (r == 0) { ok = false; break; } }
    if (ok && ord == Q - 1) return true;
  }
  return false;
}
struct V { int a[3]; };
vector<V> pts; map<array<int,3>, int> pidx;
int normIdx(int x, int y, int z) {
  int c[3] = {x, y, z}; int f = -1; for (int i = 0; i < 3; i++) if (c[i]) { f = i; break; }
  if (f < 0) return -1; int iv = INV[c[f]]; array<int,3> k; for (int i = 0; i < 3; i++) k[i] = MUL[c[i]][iv];
  return pidx.at(k);
}
int main(int argc, char** argv) {
  p = atoi(argv[1]); e = atoi(argv[2]); Q = 1; for (int i = 0; i < e; i++) Q *= p; q = 1; for (int i = 0; i < e / 2; i++) q *= p;
  int maxSol = argc > 3 ? atoi(argv[3]) : 1000000;
  if (!buildField()) { puts("no field"); return 1; }
  MUL.assign(Q, vector<int>(Q)); ADD.assign(Q, vector<int>(Q)); NEG.assign(Q, 0); INV.assign(Q, 0);
  for (int a = 0; a < Q; a++) for (int b = 0; b < Q; b++) { MUL[a][b] = pmul(a, b); ADD[a][b] = padd(a, b); }
  for (int a = 0; a < Q; a++) for (int b = 0; b < Q; b++) { if (ADD[a][b] == 0) NEG[a] = b; if (MUL[a][b] == 1) INV[a] = b; }
  vector<char> inFq(Q); vector<int> Fq; for (int a = 0; a < Q; a++) if (fpow(a, q) == a) { inFq[a] = 1; Fq.push_back(a); }
  assert((int)Fq.size() == q);
  // points
  for (int x = 0; x < Q; x++) for (int y = 0; y < Q; y++) for (int z = 0; z < Q; z++) {
    int c[3] = {x, y, z}; int f = -1; for (int i = 0; i < 3; i++) if (c[i]) { f = i; break; }
    if (f < 0 || c[f] != 1) continue; pidx[{x, y, z}] = pts.size(); pts.push_back({{x, y, z}});
  }
  int NP = pts.size(); fprintf(stderr, "Q=%d q=%d points=%d\n", Q, q, NP);
  int W = (NP + 63) / 64;
  // lines: same index set as points (dual coordinates); incidence: dot = 0
  auto dot = [&](int P, int L) { int s = 0; for (int i = 0; i < 3; i++) s = ADD[s][MUL[pts[P].a[i]][pts[L].a[i]]]; return s; };
  vector<vector<int>> linePts(NP); vector<vector<uint64_t>> lineBits(NP, vector<uint64_t>(W, 0));
  for (int L = 0; L < NP; L++) for (int P = 0; P < NP; P++) if (dot(P, L) == 0) { linePts[L].push_back(P); lineBits[L][P >> 6] |= 1ULL << (P & 63); }
  // line through two points
  vector<int> joinL((size_t)NP * NP, -1);
  for (int L = 0; L < NP; L++) for (int a : linePts[L]) for (int b : linePts[L]) if (a != b) joinL[(size_t)a * NP + b] = L;
  // sublines
  map<vector<int>, int> subIdx; vector<vector<int>> subPts; vector<int> subLine;
  for (int L = 0; L < NP; L++) {
    auto& lp = linePts[L];
    for (int vi = 0; vi < (int)lp.size(); vi++) for (int wi = vi + 1; wi < (int)lp.size(); wi++) for (int c = 1; c < Q; c++) {
      int v = lp[vi], w = lp[wi]; vector<int> S; S.push_back(v);
      for (int lam : Fq) { int l = MUL[lam][c]; int x[3]; for (int i = 0; i < 3; i++) x[i] = ADD[pts[w].a[i]][MUL[l][pts[v].a[i]]]; S.push_back(normIdx(x[0], x[1], x[2])); }
      sort(S.begin(), S.end());
      if (S[0] != v) continue;
      if (!subIdx.count(S)) { subIdx[S] = subPts.size(); subPts.push_back(S); subLine.push_back(L); }
    }
  }
  int NS = subPts.size(); fprintf(stderr, "sublines=%d (expected %d)\n", NS, NP * q * (q * q + 1));
  assert(NS == NP * q * (q * q + 1));
  // base subline B0 = {(1,l,0): l in Fq} u {(0,1,0)}
  vector<int> B0v; B0v.push_back(normIdx(0, 1, 0)); for (int l : Fq) B0v.push_back(normIdx(1, l, 0)); sort(B0v.begin(), B0v.end());
  int B0 = subIdx.at(B0v);
  auto bits = [&](const vector<int>& S) { vector<uint64_t> b(W, 0); for (int P : S) b[P >> 6] |= 1ULL << (P & 63); return b; };
  vector<vector<uint64_t>> subBits(NS); for (int s = 0; s < NS; s++) subBits[s] = bits(subPts[s]);
  auto inter = [&](const vector<uint64_t>& a, const vector<uint64_t>& b) { for (int i = 0; i < W; i++) if (a[i] & b[i]) return true; return false; };
  // group generators of Stab(B0) acting on points: p -> p M (row vector), optional Frobenius
  int g = -1; for (int a : Fq) if (a && a != 1) { int r = a, o = 1; while (r != 1) { r = MUL[r][a]; o++; } if (o == q - 1) { g = a; break; } }
  if (q == 2) g = 1;
  int w = p; // primitive element x of F_Q
  vector<array<int,9>> mats; auto I = [&]() { array<int,9> M{}; M[0] = M[4] = M[8] = 1; return M; };
  { auto M = I(); M[1] = 1; mats.push_back(M); }            // (x,y,z)->(x, x+y, z)
  { auto M = I(); M[0] = g; mats.push_back(M); }
  { array<int,9> M{}; M[1] = 1; M[3] = 1; M[8] = 1; mats.push_back(M); }
  { int t = 1; for (int i = 0; i < e; i++) { auto M = I(); M[6] = t; mats.push_back(M); auto M2 = I(); M2[7] = t; mats.push_back(M2); t = MUL[t][w]; } }
  { auto M = I(); M[8] = w; mats.push_back(M); }
  vector<vector<int>> gens;
  for (auto& M : mats) { vector<int> perm(NP); for (int P = 0; P < NP; P++) { int y[3]; for (int j = 0; j < 3; j++) { int s = 0; for (int i = 0; i < 3; i++) s = ADD[s][MUL[pts[P].a[i]][M[3 * i + j]]]; y[j] = s; } perm[P] = normIdx(y[0], y[1], y[2]); } gens.push_back(perm); }
  { vector<int> perm(NP); for (int P = 0; P < NP; P++) perm[P] = normIdx(fpow(pts[P].a[0], p), fpow(pts[P].a[1], p), fpow(pts[P].a[2], p)); gens.push_back(perm); }
  // check gens fix B0
  for (auto& gp : gens) { vector<int> S; for (int P : subPts[B0]) S.push_back(gp[P]); sort(S.begin(), S.end()); assert(S == subPts[B0]); }
  // candidates compatible with B0
  auto compat = [&](int a, int b) { return !inter(subBits[a], subBits[b]) && !inter(subBits[a], lineBits[subLine[b]]) && !inter(subBits[b], lineBits[subLine[a]]); };
  vector<int> cand; for (int s = 0; s < NS; s++) if (s != B0 && compat(s, B0)) cand.push_back(s);
  fprintf(stderr, "candidates after B0: %zu\n", cand.size());
  // orbits of Stab(B0) on all sublines (union-find)
  vector<int> par(NS); iota(par.begin(), par.end(), 0);
  function<int(int)> fnd = [&](int x) { while (par[x] != x) { par[x] = par[par[x]]; x = par[x]; } return x; };
  for (auto& gp : gens) for (int s = 0; s < NS; s++) { vector<int> S; for (int P : subPts[s]) S.push_back(gp[P]); sort(S.begin(), S.end()); int t = subIdx.at(S); int a = fnd(s), b = fnd(t); if (a != b) par[a] = b; }
  vector<int> reps; { set<int> seen; for (int s : cand) if (!seen.count(fnd(s))) { seen.insert(fnd(s)); reps.push_back(s); } }
  fprintf(stderr, "orbit reps for B1: %zu\n", reps.size());
  long long nsol = 0, nodes = 0; int maxDepth = 0; bool noPrune = argc > 4 && atoi(argv[4]);
  if (argc > 5 && atoi(argv[5])) { reps = cand; fprintf(stderr, "symmetry reduction OFF\n"); }
  vector<int> chosen; chosen.push_back(B0);
  // recursive search; blocked: points forbidden for new subline; chosenPts: union of chosen points
  function<void(vector<uint64_t>&, vector<uint64_t>&, const vector<int>&, int)> rec = [&](vector<uint64_t>& blocked, vector<uint64_t>& chosenPts, const vector<int>& cands, int depth) {
    nodes++;
    if ((int)chosen.size() > maxDepth) { maxDepth = chosen.size(); fprintf(stderr, "reached %d sublines\n", maxDepth); }
    if ((int)chosen.size() == q) {
      nsol++;
      if (nsol <= maxSol) { printf("SOLUTION"); for (int s : chosen) { printf(" ["); for (int P : subPts[s]) printf("(%d,%d,%d)", pts[P].a[0], pts[P].a[1], pts[P].a[2]); printf("]"); } printf("\n"); fflush(stdout); }
      return;
    }
    for (size_t ci = 0; ci < cands.size(); ci++) {
      int s = cands[ci];
      // new blocked set and chosen points
      vector<uint64_t> nb = blocked, nc = chosenPts;
      for (int i = 0; i < W; i++) nb[i] |= lineBits[subLine[s]][i];
      for (int c : subPts[s]) for (int x = 0; x < NP; x++) if (chosenPts[x >> 6] >> (x & 63) & 1) { int L = joinL[(size_t)c * NP + x]; for (int i = 0; i < W; i++) nb[i] |= lineBits[L][i]; }
      for (int i = 0; i < W; i++) nc[i] |= subBits[s][i];
      vector<int> nca;
      size_t start = depth == 0 ? 0 : ci + 1;
      for (size_t cj = start; cj < cands.size(); cj++) { int t = cands[cj]; if (t == s) continue; if (inter(subBits[t], nb)) continue; if (inter(lineBits[subLine[t]], nc)) continue; nca.push_back(t); }
      chosen.push_back(s);
      if (noPrune || (int)nca.size() + (int)chosen.size() >= q) rec(nb, nc, nca, depth + 1);
      chosen.pop_back();
    }
  };
  vector<uint64_t> blocked = lineBits[subLine[B0]], cp = subBits[B0];
  // depth 0: only orbit reps as B1; candidates for later depth: all cand (no ordering wrt B1)
  for (int r : reps) {
    vector<int> one = {r};
    // emulate: choose r, then filter all cand
    vector<uint64_t> nb = blocked, nc = cp;
    for (int i = 0; i < W; i++) nb[i] |= lineBits[subLine[r]][i];
    for (int c : subPts[r]) for (int x : subPts[B0]) { int L = joinL[(size_t)c * NP + x]; for (int i = 0; i < W; i++) nb[i] |= lineBits[L][i]; }
    for (int i = 0; i < W; i++) nc[i] |= subBits[r][i];
    vector<int> nca; for (int t : cand) { if (t == r) continue; if (inter(subBits[t], nb)) continue; if (inter(lineBits[subLine[t]], nc)) continue; nca.push_back(t); }
    fprintf(stderr, "rep %d: %zu candidates for B2\n", r, nca.size());
    chosen.push_back(r);
    if (q == 2) { rec(nb, nc, nca, 1); } else rec(nb, nc, nca, 1);
    chosen.pop_back();
  }
  printf("max number of sublines found: %d\n", maxDepth);
  printf("q=%d total solutions (B0 fixed, B1 orbit reps, rest unordered): %lld nodes %lld\n", q, nsol, nodes);
  return 0;
}
