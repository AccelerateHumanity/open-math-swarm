// Prime labelings of all tori C_s x C_t (s<=t even, >=4), all cylinders P_m x C_t (m odd >=3, t even >=4)
// and all prisms P_2 x C_t (t even >=4) with N = s*t < LIMIT.
// Usage: ./small LIMIT PART NPARTS      Exits with status 1 if some graph is not settled.
// The search is heuristic (snake labeling, then random exchanges); every labeling found is passed to verify(),
// which knows only the definition of the graph and of a prime labeling.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
typedef vector<int> VI;

// ---- independent verification -------------------------------------------------------------
// vertex (i,j), 0<=i<s, 0<=j<t, has label f[i+s*j]; j is cyclic; i is cyclic iff wrap_i
bool verify(int s, int t, bool wrap_i, const VI& f) {
  long N = (long)s * t;
  if ((long)f.size() != N) return false;
  vector<char> seen(N + 1, 0);
  for (long k = 0; k < N; k++) {
    if (f[k] < 1 || f[k] > N || seen[f[k]]) return false;
    seen[f[k]] = 1;
  }
  for (int i = 0; i < s; i++)
    for (int j = 0; j < t; j++) {
      int x = f[i + s * j];
      if (std::gcd(x, f[i + s * ((j + 1) % t)]) != 1) return false;
      if (i + 1 < s ? std::gcd(x, f[i + 1 + s * j]) != 1 : (wrap_i && std::gcd(x, f[s * j]) != 1)) return false;
    }
  return true;
}

// ---- search -------------------------------------------------------------------------------
vector<char> isp;
struct G { int s, t; bool wi, wj; };   // block columns have size s; either direction may be a path here
static inline int nb(const G& g, int v, int* o) {
  int i = v % g.s, j = v / g.s, c = 0;
  if (i + 1 < g.s) o[c++] = v + 1; else if (g.wi) o[c++] = v - i;
  if (i > 0) o[c++] = v - 1; else if (g.wi) o[c++] = v + g.s - 1;
  if (j + 1 < g.t) o[c++] = v + g.s; else if (g.wj) o[c++] = i;
  if (j > 0) o[c++] = v - g.s; else if (g.wj) o[c++] = i + g.s * (g.t - 1);
  return c;
}
static inline bool cop(int a, int b) { while (b) { int r = a % b; a = b; b = r; } return a == 1; }
static int badat(const G& g, const VI& f, int v) {
  int o[4], c = nb(g, v, o), b = 0;
  for (int k = 0; k < c; k++) b += !cop(f[v], f[o[k]]);
  return b;
}
bool repair(const G& g, VI& f, mt19937_64& rng, long budget) {
  int N = g.s * g.t; VI q; long tot = 0;
  for (int v = 0; v < N; v++) { int b = badat(g, f, v); tot += b; if (b) q.push_back(v); }
  tot /= 2;
  while (tot && budget > 0) {
    size_t k = rng() % q.size(); int v = q[k], b = badat(g, f, v);
    if (!b) { q[k] = q.back(); q.pop_back(); continue; }
    for (int tr = 0; tr < 60; tr++) {
      budget--;
      int w = rng() % N;
      if (w == v || ((f[w] ^ f[v]) & 1)) continue;     // same parity, hence same colour, hence not adjacent
      int b1 = badat(g, f, v) + badat(g, f, w); swap(f[v], f[w]);
      int b2 = badat(g, f, v) + badat(g, f, w);
      if (b2 < b1 || (b2 == b1 && rng() % 4 == 0)) {
        tot += b2 - b1; q.push_back(w);
        int o[4], c = nb(g, v, o); for (int x = 0; x < c; x++) q.push_back(o[x]);
        c = nb(g, w, o); for (int x = 0; x < c; x++) q.push_back(o[x]);
        break;
      }
      swap(f[v], f[w]);
    }
  }
  return tot == 0;
}
// snake labeling with block order v_j of the Hamiltonian cycle belonging to a<b (t = 2k)
VI snake(int s, int t, int a, int b) {
  int k = t / 2; VI f(s * t);
  for (int j = 0; j < t; j++) {
    long y = j % 2 ? 2L * a - 1 - (long)(j - 1) * (b - a) : (long)j * (b - a);
    y = ((y % t) + t) % t;
    for (int i = 0; i < s; i++) f[i + s * j] = (int)y * s + (j % 2 ? s - 1 - i : i) + 1;
  }
  (void)k; return f;
}
bool okc(int s, int k, int c) {
  return c == 0 ? isp[2 * k * s + 1] : (isp[2 * c * s + 1] && isp[(2 * k + 2 * c) * s + 1]);
}
VI transpose(int s, int t, const VI& f) { VI g(s * t); for (int i = 0; i < s; i++) for (int j = 0; j < t; j++) g[j + t * i] = f[i + s * j]; return g; }
long nrule = 0, nrep = 0, nhard = 0;
// labels the graph with i-direction of size s (cyclic iff wi) and j-direction of size t (cyclic, t even)
bool solve(int s, int t, bool wi, VI& f) {
  for (int orient = 0; orient < 2; orient++) {
    int S = orient ? t : s, T = orient ? s : t;       // S = block length, T = number of blocks
    if (T % 2 || T < 4) continue;
    G g{S, T, orient ? true : wi, orient ? wi : true};
    VI cs; for (int c = 0; c < T / 2 && cs.size() < 40; c++) if (okc(S, T / 2, c)) cs.push_back(c);
    for (size_t x = 0; x < cs.size(); x++) for (size_t y = 0; y < x; y++) if (std::gcd(cs[x] - cs[y], T / 2) == 1) {
      VI h = snake(S, T, cs[y], cs[x]);
      mt19937_64 rng(1000003ULL * s + t);
      if (repair(g, h, rng, 200000 + 40L * s * t)) { f = orient ? transpose(S, T, h) : h; nrule++; return true; }
      x = cs.size(); break;
    }
  }
  for (int att = 0; att < 400; att++) {
    int S = s, T = t; G g{S, T, wi, true};
    mt19937_64 rng(777767ULL * s + 31 * t + 9973ULL * att);
    int k = T / 2, a = 0, b = 1;
    if (k > 1) { int bestc = -1; for (int z = 0; z < 60; z++) { int x = rng() % k, y = rng() % k; if (x > y) swap(x, y);
        if (x == y || std::gcd(y - x, k) != 1) continue;
        auto sc = [&](int c) { return c == 0 ? 2 * isp[2 * k * S + 1] : isp[2 * c * S + 1] + isp[(2 * k + 2 * c) * S + 1]; };
        if (sc(x) + sc(y) > bestc) bestc = sc(x) + sc(y), a = x, b = y; } }
    VI h = snake(S, T, a, b);
    if (repair(g, h, rng, 200000 + 400L * s * t)) { f = h; att ? nhard++ : nrep++; return true; }
  }
  return false;
}
int main(int argc, char** argv) {
  int L = atoi(argv[1]), part = atoi(argv[2]), np = atoi(argv[3]);
  isp.assign(3 * L + 10, 1); isp[0] = isp[1] = 0;
  for (long p = 2; p * p < (long)isp.size(); p++) if (isp[p]) for (long q = p * p; q < (long)isp.size(); q += p) isp[q] = 0;
  long id = 0, ntor = 0, ncyl = 0, npr = 0, fail = 0, sumN = 0; uint64_t hash = 1469598103934665603ULL;
  for (int s = 2; s < L; s++)
    for (int t = 4; (long)s * t < L; t += 2) {
      bool wi = s % 2 == 0 && s >= 4;
      if (wi && t < s) continue;                          // tori are listed once, with s <= t
      if (id++ % np != part) continue;
      VI f;
      if (!solve(s, t, wi, f) || !verify(s, t, wi, f)) { fail++; printf("NOT SETTLED s=%d t=%d %s\n", s, t, wi ? "torus" : "cylinder"); fflush(stdout); continue; }
      (wi ? ntor : s == 2 ? npr : ncyl)++; sumN += (long)s * t;
      for (int x : f) hash = (hash ^ (uint64_t)x) * 1099511628211ULL;
    }
  printf("N<%d part %d/%d: tori %ld, cylinders with odd path %ld, prisms %ld, not settled %ld; vertices %ld; by rule %ld, direct %ld, restarts %ld; hash %016lx\n",
         L, part, np, ntor, ncyl, npr, fail, sumN, nrule, nrep, nhard, (unsigned long)hash);
  return fail ? 1 : 0;
}
