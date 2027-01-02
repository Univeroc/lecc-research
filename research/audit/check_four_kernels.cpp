// Independent kernel expansion and one-hole walk check, C++17. No input files.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <tuple>
#include <unordered_set>
#include <vector>
using namespace std;
using Edge = pair<int, int>;
using Word = array<int, 4>;
int b, n, d, kernels = 0;
vector<Edge> core, E;
int degs[10], subd[13], nb[15], used[15], color[22], side[15];
vector<int> incident[15], around[22];
Word T;
map<Word, int> idx;
map<int, set<int>> masks;
long long placements = 0, survivors = 0, walks = 0;
map<pair<int, int>, long long> results;
Word norm(Word x) {
  int a[9] = {}, cnt = 0;
  for (int &j : x) {
    if (!a[j])
      a[j] = ++cnt;
    j = a[j] - 1;
  }
  return x;
}
int permuted(int rel, Word p) {
  int r = 0;
  for (auto [w, i] : idx)
    if (rel & (1 << i)) {
      Word y{};
      for (int j = 0; j < 4; j++)
        y[j] = w[p[j]];
      r |= 1 << idx.at(norm(y));
    }
  return r;
}
int signat;
void ordinary(int i, int top) {
  if (i == (int)E.size()) {
    Word x{};
    for (int j = 0; j < 4; j++)
      x[j] = 7 ^ used[T[j]];
    signat |= 1 << idx.at(norm(x));
    return;
  }
  auto [u, v] = E[i];
  for (int c = 1; c <= max(1, min(4, top * 2)); c *= 2) {
    if ((used[u] | used[v]) & c)
      continue;
    used[u] += c;
    used[v] += c;
    ordinary(i + 1, max(top, c));
    used[u] -= c;
    used[v] -= c;
  }
}
int port[15], h;
bool walk(int i, unordered_set<uint64_t> &seen, unsigned &holes) {
  uint64_t key = 0;
  for (int j = 0; j < (int)E.size(); j++)
    key = (key << 3) + color[j];
  if (!seen.insert(key).second)
    return true;
  holes |= 1U << i;
  int cnt[5] = {};
  for (int j : around[i])
    cnt[color[j]]++;
  auto [x, y] = E[i];
  cnt[side[x]]++;
  cnt[side[y]]++;
  for (int c : {1, 2, 4})
    if (!cnt[c] || ((side[x] == c || side[y] == c) && cnt[c] == 1))
      return false;
  for (int j : around[i])
    if (cnt[color[j]] == 1) {
      swap(color[i], color[j]);
      bool ok = walk(j, seen, holes);
      swap(color[i], color[j]);
      if (!ok)
        return false;
    }
  return true;
}
bool searchHole(int j, int top) {
  if (j == (int)E.size()) {
    // A fresh search for EACH starting configuration. Early exits are safe
    // here.
    walks++;
    unordered_set<uint64_t> seen;
    unsigned holes = 0;
    return walk(h, seen, holes) && holes == (1U << E.size()) - 1;
  }
  auto [x, y] = E[j];
  if (j == h) {
    color[j] = 0;
    return searchHole(j + 1, top);
  }
  for (int c = 1; c <= max(1, min(4, 2 * top)); c *= 2) {
    if ((used[x] | used[y]) & c)
      continue;
    color[j] = c;
    used[x] += c;
    used[y] += c;
    bool ok = searchHole(j + 1, max(top, c));
    used[x] -= c;
    used[y] -= c;
    if (ok)
      return true;
  }
  return false;
}
void boundary(int i, int top) {
  if (i < 4) {
    int v = T[i];
    for (int c : {0, 1, 2, 4}) {
      if (c > max(1, 2 * top))
        continue;
      bool ok = true;
      for (int j = 0; j < i; j++)
        if ((nb[v] >> T[j] & 1) && (!c || side[T[j]] != c))
          ok = false;
      if (!ok)
        continue;
      used[v] = side[v] = c;
      boundary(i + 1, max(top, c));
      used[v] = side[v] = 0;
    }
    return;
  }
  for (auto [w, k] : idx)
    if (signat >> k & 1) {
      bool ok = true;
      for (int j = 0; j < 4; j++)
        for (int t = 0; t < j; t++) {
          int x = side[T[j]], y = side[T[t]];
          if (x && y && ((x == y) != (w[j] == w[t])))
            ok = false;
        }
      if (ok)
        return;
    }
  if (!searchHole(0, top))
    return;
  // Check a short replacement for every ordinary word, up to all port
  // permutations.
  int cover = 0;
  bool same = side[T[0]] != 0;
  for (int j = 1; j < 4; j++)
    same &= side[T[j]] == side[T[0]];
  if (same)
    for (int r : masks[3632])
      if (!(r & ~signat) && n > 5)
        cover |= r;
  if (n > 11)
    for (int m : {22, 180, 7296})
      for (int r : masks[m])
        if (!(r & ~signat))
          cover |= r;
  // For the free terminal rule the ENTIRE relation must have this form.
  for (int r : masks[2192])
    if (r == signat)
      cover |= r;
  if (cover != signat) {
    cerr << "unresolved " << b << " " << n << " " << signat << " " << cover
         << endl;
    exit(2);
  }
  results[{n, same}]++;
}
void place() {
  placements++;
  signat = 0;
  ordinary(0, 0);
  if (!signat)
    return;
  // Do NOT filter by the costs or relations of the large replacement gadgets.
  survivors++;
  int p = b;
  while (find(T.begin(), T.end(), p) != T.end())
    p++;
  h = incident[p].back();
  boundary(0, 0);
}
void expand() {
  E.clear();
  fill(nb, nb + n, 0);
  int v = b;
  auto add = [](int x, int y) {
    if (x == y || (nb[x] >> y & 1) || (nb[x] & nb[y]))
      return false;
    nb[x] |= 1 << y;
    nb[y] |= 1 << x;
    E.emplace_back(x, y);
    return true;
  };
  for (int i = 0; i < (int)core.size(); i++) {
    auto [x, y] = core[i];
    for (int j = 0; j < subd[i]; j++) {
      if (!add(x, v))
        return;
      x = v++;
    }
    if (!add(x, y))
      return;
  }
  assert(v == n && E.size() <= 18);
  for (int i = 0; i < n; i++)
    incident[i].clear();
  for (int i = 0; i < (int)E.size(); i++) {
    auto [x, y] = E[i];
    incident[x].push_back(i);
    incident[y].push_back(i);
  }
  for (int i = 0; i < (int)E.size(); i++) {
    auto [x, y] = E[i];
    around[i].clear();
    for (int z : {x, y})
      for (int j : incident[z])
        if (i != j)
          around[i].push_back(j);
  }
  int nforced = 0;
  vector<int> opt;
  for (int i = b; i < n; i++) {
    if (nb[i] >> b) {
      if (nforced >= 4)
        return;
      T[nforced++] = i;
    } else
      opt.push_back(i);
  }
  for (int s = 0; s < 1 << (int)opt.size(); s++)
    if (__builtin_popcount(s) == 4 - nforced) {
      int j = nforced;
      for (int i = 0; i < (int)opt.size(); i++)
        if (s >> i & 1)
          T[j++] = opt[i];
      place();
    }
}
void subdivide(int i, int left, int forced) {
  if (i == (int)core.size()) {
    if (!left)
      expand();
    return;
  }
  auto [x, y] = core[i];
  int l = (x == y ? 3 : 0);
  if (i && core[i] == core[i - 1])
    l = max(l, max(1, subd[i - 1]));
  for (int j = l; j <= left && j <= 4; j++) {
    int f = forced + (j > 1 ? j : 0);
    if (f > 4)
      break;
    subd[i] = j;
    subdivide(i + 1, left - j, f);
  }
}
set<vector<Edge>> seenC;
void kernel() {
  int x = 0;
  while (x < b && !degs[x])
    x++;
  if (x == b) {
    int cover = 1;
    for (int i = 0; i < b; i++)
      for (auto [u, v] : core)
        if ((cover >> u & 1) || (cover >> v & 1))
          cover |= (1 << u) | (1 << v);
    if (cover + 1 != 1 << b)
      return;
    // Isomorphism check against a small list of representatives via
    // backtracking.
    int M[8][8] = {};
    for (auto [u, v] : core) {
      M[u][v]++;
      M[v][u]++;
    }
    for (auto &rep : seenC) {
      int N[8][8] = {}, p[8];
      for (auto [u, v] : rep) {
        N[u][v]++;
        N[v][u]++;
      }
      auto iso = [&](auto &&self, int i, int mask) -> bool {
        if (i == b)
          return true;
        for (int j = 0; j < b; j++)
          if (!(mask >> j & 1) && M[i][i] == N[j][j]) {
            p[i] = j;
            int t = 0;
            while (t < i && M[i][t] == N[j][p[t]])
              t++;
            if (t == i && self(self, i + 1, mask | 1 << j))
              return true;
          }
        return false;
      };
      if (iso(iso, 0, 0))
        return;
    }
    seenC.insert(core);
    kernels++;
    for (n = b + 5; n <= 14; n++) {
      d = n - b;
      subdivide(0, d, 0);
    }
    return;
  }
  int lo = !core.empty() && core.back().first == x ? core.back().second : x;
  for (int y = lo; y < b; y++)
    if (degs[y] > (x == y)) {
      degs[x]--;
      degs[y]--;
      core.emplace_back(x, y);
      kernel();
      core.pop_back();
      degs[x]++;
      degs[y]++;
    }
}
int main() {
  for (int i = 0; i < 81; i++) {
    Word w{};
    int t = i;
    for (auto &j : w) {
      j = t % 3;
      t /= 3;
    }
    idx[norm(w)] = 0;
  }
  int t = 0;
  for (auto &[w, i] : idx)
    i = t++;
  Word q{0, 1, 2, 3};
  do {
    for (int m : {22, 180, 2192, 3632, 7296})
      masks[m].insert(permuted(m, q));
  } while (next_permutation(q.begin(), q.end()));
  E = {{0, 2}, {0, 3}, {1, 3}, {1, 4}, {2, 4}};
  T = {1, 2, 0, 3};
  signat = 0;
  ordinary(0, 0);
  assert(signat == 3632);
  for (b = 4; b <= 8; b += 2) {
    kernels = 0;
    seenC.clear();
    fill(degs, degs + b, 3);
    kernel();
    cout << "cubic vertices " << b << " kernels " << kernels
         << " placements cumulative " << placements << " ordinary " << survivors
         << " starts " << walks << endl;
  }
  for (auto [p, k] : results)
    cout << "closed n=" << p.first << " equal=" << p.second << " count=" << k
         << endl;
  assert(survivors > 0 && walks > 0 && results.count({11, 1}) &&
         results.count({11, 0}) && results.count({13, 1}));
  cout << "all covered" << endl;
}
