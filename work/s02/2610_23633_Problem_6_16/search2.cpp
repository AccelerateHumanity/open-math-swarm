// Exhaustive search for Problem 6.16 (arXiv 2610.23633) in the case m = 2:
// q pairwise "compatible" Baer sublines B_0..B_{q-1} of PG(2,q^2) such that
//  (a) B_j is disjoint from the line l_i spanned by B_i (i != j),
//  (b) no line contains points of three distinct B_i.
// These are exactly the [(2,...,2),3]_{q^2/q} MSRD systems with q blocks
// (see writeup.md for the equivalence).
// Memory-light version (search2). Usage: ./search2 p e   (Q = p^e, q = p^(e/2))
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
vector<V> pts; map<array<int,3>, int> pidx; vector<int> ptab;
int normIdx(int x, int y, int z) {
  int c[3] = {x, y, z}; int f = -1; for (int i = 0; i < 3; i++) if (c[i]) { f = i; break; }
  if (f < 0) return -1; int iv = INV[c[f]]; array<int,3> k; for (int i = 0; i < 3; i++) k[i] = MUL[c[i]][iv];
  return ptab[(k[0] * Q + k[1]) * Q + k[2]];
}

int main(int argc, char** argv) {
  p = atoi(argv[1]); e = atoi(argv[2]); Q = 1; for (int i = 0; i < e; i++) Q *= p; q = 1; for (int i = 0; i < e / 2; i++) q *= p;
  bool noPrune = argc > 3 && atoi(argv[3]); bool noSym = argc > 4 && atoi(argv[4]);
  if (!buildField()) { puts("no field"); return 1; }
  MUL.assign(Q, vector<int>(Q)); ADD.assign(Q, vector<int>(Q)); NEG.assign(Q, 0); INV.assign(Q, 0);
  for (int a = 0; a < Q; a++) for (int b = 0; b < Q; b++) { MUL[a][b] = pmul(a, b); ADD[a][b] = padd(a, b); }
  for (int a = 0; a < Q; a++) for (int b = 0; b < Q; b++) { if (ADD[a][b] == 0) NEG[a] = b; if (MUL[a][b] == 1) INV[a] = b; }
  vector<int> Fq; for (int a = 0; a < Q; a++) if (fpow(a, q) == a) Fq.push_back(a);
  assert((int)Fq.size() == q);
  for (int x = 0; x < Q; x++) for (int y = 0; y < Q; y++) for (int z = 0; z < Q; z++) {
    int c[3] = {x, y, z}; int f = -1; for (int i = 0; i < 3; i++) if (c[i]) { f = i; break; }
    if (f < 0 || c[f] != 1) continue; pidx[{x, y, z}] = pts.size(); pts.push_back({{x, y, z}});
  }
  ptab.assign(Q * Q * Q, -1); for (auto& kv : pidx) ptab[(kv.first[0] * Q + kv.first[1]) * Q + kv.first[2]] = kv.second;
  int NP = pts.size(); int W = (NP + 63) / 64; int K = q + 1;
  fprintf(stderr, "Q=%d q=%d points=%d\n", Q, q, NP);
  auto dot = [&](int P, int L) { int s = 0; for (int i = 0; i < 3; i++) s = ADD[s][MUL[pts[P].a[i]][pts[L].a[i]]]; return s; };
  vector<vector<int>> linePts(NP); vector<vector<uint64_t>> lineBits(NP, vector<uint64_t>(W, 0));
  for (int L = 0; L < NP; L++) for (int P = 0; P < NP; P++) if (dot(P, L) == 0) { linePts[L].push_back(P); lineBits[L][P >> 6] |= 1ULL << (P & 63); }
  for (int L = 0; L < NP; L++) assert((int)linePts[L].size() == Q + 1);
  vector<int> joinL((size_t)NP * NP, -1);
  for (int L = 0; L < NP; L++) for (int a : linePts[L]) for (int b : linePts[L]) if (a != b) joinL[(size_t)a * NP + b] = L;
  // primitive element x = p, coset reps of F_Q^*/F_q^* : x^0..x^q
  vector<int> creps; { int r = 1; for (int i = 0; i <= q; i++) { creps.push_back(r); r = MUL[r][p]; } }
  // sublines: S = {v} u {<w + lam c v>}, kept iff v,w are its two smallest points
  vector<int> subPts; vector<int> subLine; unordered_map<uint64_t, int> subIdx;
  auto key3 = [&](const int* S) { return ((uint64_t)S[0] * NP + S[1]) * NP + S[2]; };
  for (int L = 0; L < NP; L++) {
    auto& lp = linePts[L];
    for (int vi = 0; vi < (int)lp.size(); vi++) for (int wi = vi + 1; wi < (int)lp.size(); wi++) for (int c : creps) {
      int v = lp[vi], w = lp[wi]; int S[64]; int n = 0; S[n++] = v; bool ok = true;
      for (int lam : Fq) { int l = MUL[lam][c]; int x[3]; for (int i = 0; i < 3; i++) x[i] = ADD[pts[w].a[i]][MUL[l][pts[v].a[i]]]; int P = normIdx(x[0], x[1], x[2]); if (P < w && P != v) { ok = false; break; } S[n++] = P; }
      if (!ok) continue;
      sort(S, S + n);
      if (S[0] != v || S[1] != w) continue;
      uint64_t k = key3(S); if (subIdx.count(k)) { fprintf(stderr, "dup!\n"); return 1; }
      subIdx[k] = subLine.size(); subLine.push_back(L); for (int i = 0; i < K; i++) subPts.push_back(S[i]);
    }
  }
  int NS = subLine.size(); fprintf(stderr, "sublines=%d (expected %d)\n", NS, NP * q * (q * q + 1));
  assert(NS == NP * q * (q * q + 1));
  auto SP = [&](int s) { return &subPts[(size_t)s * K]; };
  vector<int> B0v; B0v.push_back(normIdx(0, 1, 0)); for (int l : Fq) B0v.push_back(normIdx(1, l, 0)); sort(B0v.begin(), B0v.end());
  int B0 = subIdx.at(key3(B0v.data()));
  auto hit = [&](int s, const vector<uint64_t>& b) { const int* S = SP(s); for (int i = 0; i < K; i++) if (b[S[i] >> 6] >> (S[i] & 63) & 1) return true; return false; };
  auto lineHit = [&](int L, const vector<int>& ptsList) { for (int P : ptsList) if (lineBits[L][P >> 6] >> (P & 63) & 1) return true; return false; };
  // generators of Stab(B0)
  int g = -1; for (int a : Fq) if (a && a != 1) { int r = a, o = 1; while (r != 1) { r = MUL[r][a]; o++; } if (o == q - 1) { g = a; break; } }
  if (q == 2) g = 1;
  int w = p;
  vector<array<int,9>> mats; auto I = [&]() { array<int,9> M{}; M[0] = M[4] = M[8] = 1; return M; };
  { auto M = I(); M[1] = 1; mats.push_back(M); }
  { auto M = I(); M[0] = g; mats.push_back(M); }
  { array<int,9> M{}; M[1] = 1; M[3] = 1; M[8] = 1; mats.push_back(M); }
  { int t = 1; for (int i = 0; i < e; i++) { auto M = I(); M[6] = t; mats.push_back(M); auto M2 = I(); M2[7] = t; mats.push_back(M2); t = MUL[t][w]; } }
  { auto M = I(); M[8] = w; mats.push_back(M); }
  vector<vector<int>> gens;
  for (auto& M : mats) { vector<int> perm(NP); for (int P = 0; P < NP; P++) { int y[3]; for (int j = 0; j < 3; j++) { int s = 0; for (int i = 0; i < 3; i++) s = ADD[s][MUL[pts[P].a[i]][M[3 * i + j]]]; y[j] = s; } perm[P] = normIdx(y[0], y[1], y[2]); } gens.push_back(perm); }
  { vector<int> perm(NP); for (int P = 0; P < NP; P++) perm[P] = normIdx(fpow(pts[P].a[0], p), fpow(pts[P].a[1], p), fpow(pts[P].a[2], p)); gens.push_back(perm); }
  auto img = [&](const vector<int>& gp, int s) { int S[64]; const int* T = SP(s); for (int i = 0; i < K; i++) S[i] = gp[T[i]]; sort(S, S + K); return subIdx.at(key3(S)); };
  for (auto& gp : gens) assert(img(gp, B0) == B0);
  vector<uint64_t> blocked0 = lineBits[subLine[B0]]; vector<int> chosenPts0(SP(B0), SP(B0) + K);
  vector<int> cand; for (int s = 0; s < NS; s++) if (s != B0 && !hit(s, blocked0) && !lineHit(subLine[s], chosenPts0)) cand.push_back(s);
  fprintf(stderr, "candidates after B0: %zu\n", cand.size());
  vector<int> reps;
  if (noSym) reps = cand; else {
    vector<int> par(NS); iota(par.begin(), par.end(), 0);
    auto fnd = [&](int x) { while (par[x] != x) { par[x] = par[par[x]]; x = par[x]; } return x; };
    for (auto& gp : gens) for (int s = 0; s < NS; s++) { int t = img(gp, s); int a = fnd(s), b = fnd(t); if (a != b) par[a] = b; }
    set<int> seen; for (int s : cand) if (!seen.count(fnd(s))) { seen.insert(fnd(s)); reps.push_back(s); }
    long long norb = 0; for (int s = 0; s < NS; s++) if (fnd(s) == s) norb++;
    fprintf(stderr, "Stab(B0)-orbits on all sublines: %lld; orbit reps among candidates: %zu\n", norb, reps.size());
  }
  long long nsol = 0, nodes = 0; int maxDepth = 1;
  vector<int> chosen = {B0};
  function<void(const vector<uint64_t>&, const vector<int>&, const vector<int>&, bool)> rec = [&](const vector<uint64_t>& blocked, const vector<int>& cpts, const vector<int>& cands, bool ordered) {
    nodes++;
    if ((int)chosen.size() > maxDepth) { maxDepth = chosen.size(); fprintf(stderr, "reached %d sublines\n", maxDepth); }
    if ((int)chosen.size() == q) {
      nsol++;
      printf("SOLUTION"); for (int s : chosen) { printf(" ["); for (int i = 0; i < K; i++) { int P = SP(s)[i]; printf("(%d,%d,%d)", pts[P].a[0], pts[P].a[1], pts[P].a[2]); } printf("]"); } printf("\n"); fflush(stdout);
      return;
    }
    for (size_t ci = 0; ci < cands.size(); ci++) {
      int s = cands[ci];
      vector<uint64_t> nb = blocked; vector<int> nc = cpts;
      for (int i = 0; i < W; i++) nb[i] |= lineBits[subLine[s]][i];
      for (int i = 0; i < K; i++) { int c = SP(s)[i]; for (int x : cpts) { int L = joinL[(size_t)c * NP + x]; for (int j = 0; j < W; j++) nb[j] |= lineBits[L][j]; } }
      for (int i = 0; i < K; i++) nc.push_back(SP(s)[i]);
      vector<int> nca;
      for (size_t cj = ordered ? ci + 1 : 0; cj < cands.size(); cj++) { int t = cands[cj]; if (t == s) continue; if (hit(t, nb)) continue; if (lineHit(subLine[t], nc)) continue; nca.push_back(t); }
      chosen.push_back(s);
      if (chosen.size() == 2) fprintf(stderr, "B1=%d: %zu candidates for B2\n", s, nca.size());
      if (noPrune || (int)nca.size() + (int)chosen.size() >= q) rec(nb, nc, nca, true);
      chosen.pop_back();
    }
  };
  // level B1: iterate over reps, but candidate pool for B2.. is all of cand
  for (int r : reps) {
    vector<int> pool; pool.push_back(r); for (int t : cand) if (t != r) pool.push_back(t);
    // trick: call body for s = r only
    vector<uint64_t> nb = blocked0; vector<int> nc = chosenPts0;
    for (int i = 0; i < W; i++) nb[i] |= lineBits[subLine[r]][i];
    for (int i = 0; i < K; i++) { int c = SP(r)[i]; for (int x : chosenPts0) { int L = joinL[(size_t)c * NP + x]; for (int j = 0; j < W; j++) nb[j] |= lineBits[L][j]; } }
    for (int i = 0; i < K; i++) nc.push_back(SP(r)[i]);
    vector<int> nca; for (int t : cand) { if (t == r) continue; if (hit(t, nb)) continue; if (lineHit(subLine[t], nc)) continue; nca.push_back(t); }
    if (reps.size() < 20) fprintf(stderr, "B1=%d: %zu candidates for B2\n", r, nca.size());
    chosen.push_back(r);
    if (noPrune || (int)nca.size() + 2 >= q) rec(nb, nc, nca, true);
    chosen.pop_back();
  }
  printf("q=%d: solutions (B0 fixed, B1 up to Stab(B0)) = %lld, search nodes %lld, max number of mutually compatible sublines found = %d%s\n", q, nsol, nodes, maxDepth, noPrune ? "" : " (pruned search: max only meaningful if =q)");
  return 0;
}
