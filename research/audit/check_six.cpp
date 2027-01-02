// Verify the lower bound for six designated degree-two vertices.
// Input is the support of a cubic multigraph, in graph6 (orders 6,8,10).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Edge = pair<int, int>;
int n, t, nb[32], used[32], deg[32], mask[32], partner[32];
long long graphs[16], kernels[16], tested[16][16], solved[16][16], visits;
vector<Edge> support, sing, edges;
vector<int> sets;
bool initial;
bool pairable(int s) {
  if (!s)
    return true;
  int v = __builtin_ctz(s);
  int rest = s ^ (1 << v);
  for (int p = mask[v] & rest; p; p &= p - 1)
    if (pairable(rest ^ (p & -p)))
      return true;
  return false;
}
void record() {
  ++visits;
  int a[8] = {}, full = (1 << t) - 1;
  for (int i = 0; i < t; i++)
    a[7 ^ used[n + i]] |= 1 << i;
  if (initial) {
    initial = false;
    solved[n][t]++;
    for (int j = 0; j < t; j++)
      mask[j] = full;
    for (int s = full; s; s = (s - 1) & full)
      if (__builtin_popcount(s) == 6)
        sets.push_back(s);
  }
  for (int i = 0; i < t; i++)
    mask[i] &= ~a[7 ^ used[n + i]];
  int k = 0;
  for (int s : sets)
    if (__builtin_popcount(s & a[1]) == 2 &&
        __builtin_popcount(s & a[2]) == 2 &&
        __builtin_popcount(s & a[4]) == 2 && pairable(s))
      sets[k++] = s;
  sets.resize(k);
}
void color(int i, int mx) {
  if (i == (int)edges.size()) {
    record();
    return;
  }
  auto [u, v] = edges[i];
  int poss = 7 & ~(used[u] | used[v]);
  for (int c = 1; c <= min(4, max(1, 2 * mx)); c *= 2)
    if (poss & c) {
      used[u] ^= c;
      used[v] ^= c;
      color(i + 1, max(c, mx));
      used[u] ^= c;
      used[v] ^= c;
      if (!initial && sets.empty())
        return;
    }
}
void test(int select) {
  edges.clear();
  fill(nb, nb + n, 0);
  int id = n;
  for (int j = 0; j < (int)sing.size(); j++)
    if (!(select >> j & 1)) {
      auto [u, v] = sing[j];
      if (nb[u] & nb[v])
        return;
      nb[u] |= 1 << v;
      nb[v] |= 1 << u;
      edges.emplace_back(u, v);
    }
  for (auto [u, v] : support)
    if (!(nb[u] >> v & 1)) {
      auto add = [&]() {
        edges.emplace_back(u, id);
        edges.emplace_back(v, id);
        ++id;
      };
      add();
      if (deg[u] == 2 && deg[v] == 2 && (partner[u] == v))
        add();
    }
  assert(id == n + t && int(edges.size()) == 3 * n / 2 + t);
  ++tested[n][t];
  initial = true;
  sets.clear();
  color(0, 0);
  if (!sets.empty()) {
    cerr << "unexpected six positions " << n << " " << t << " " << sets[0]
         << endl;
    for (auto [x, y] : edges)
      cerr << x << "-" << y << " ";
    cerr << endl;
    exit(2);
  }
}
void doubles(int left) {
  if (left) {
    int x = __builtin_ctz(left);
    for (auto [u, v] : support) {
      if (u != x && v != x)
        continue;
      int y = u ^ v ^ x;
      if ((left >> y) & 1) {
        partner[x] = y;
        partner[y] = x;
        doubles(left ^ (1 << x) ^ (1 << y));
        partner[x] = partner[y] = -1;
      }
    }
    return;
  }
  ++kernels[n];
  sing.clear();
  for (auto [u, v] : support)
    if (partner[u] != v)
      sing.emplace_back(u, v);
  int forced = 3 * n / 2 - int(sing.size());
  for (t = 8; n + t + 6 <= 24 && 2 * t <= 3 * n; t++) {
    for (int i = 0; i < (1 << sing.size()); i++)
      if (__builtin_popcount(i) + forced == t)
        test(i);
  }
}
int main() {
#ifdef NDEBUG
#error Enable assertions
#endif
  string g;
  while (cin >> g) {
    n = g[0] - 63;
    assert(n == 6 || n == 8 || n == 10);
    graphs[n]++;
    support.clear();
    fill(deg, deg + n, 0);
    fill(partner, partner + 32, -1);
    int k = 0;
    for (int y = 1; y < n; y++)
      for (int x = 0; x < y; x++, k++)
        if ((g.at(1 + k / 6) - 63) >> (5 - k % 6) & 1) {
          ++deg[x];
          ++deg[y];
          support.emplace_back(x, y);
        }
    int m = 0;
    for (int x = 0; x < n; x++) {
      assert(deg[x] == 2 || deg[x] == 3);
      if (deg[x] == 2)
        m |= 1 << x;
    }
    doubles(m);
  }
  assert(graphs[6] == 11 && graphs[8] == 60 && graphs[10] == 458);
  assert(kernels[6] == 7 && kernels[8] == 21 && kernels[10] == 92);
  assert(tested[6][9] == 7 && tested[8][9] == 2050);
  assert(tested[6][8] == 41 && tested[8][8] == 3805 && tested[8][10] == 767 &&
         tested[10][8] == 147236);
  for (int b : {6, 8, 10}) {
    assert(graphs[b] && kernels[b] && tested[b][8] && solved[b][8]);
    cout << "support " << b << " " << graphs[b] << " doubles " << kernels[b]
         << endl;
    for (int d = 8; d <= 12; d++)
      if (tested[b][d])
        cout << b << "+" << d << " tested " << tested[b][d] << " colorable "
             << solved[b][d] << endl;
  }
  cout << "no rigid six, colorings visited " << visits << endl;
}
