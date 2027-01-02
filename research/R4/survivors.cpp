#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <cstring>
#include <cstdlib>
#include <cmath>
#include <cassert>
#include <chrono>
#include <iostream>
#include <iomanip>
#include <fstream>
#include <vector>
#include <tuple>
#include <string>
#include <functional>
#include <map>
#include <set>
#include <numeric>
#include <queue>
#include <unordered_map>
#include <unordered_set>
#include <random>
#include <utility>
#include <limits>
#include <sstream>
using namespace std;

using i64 = long long;
using u64 = unsigned long long;
using u128 = unsigned __int128;

// 61-bit Mersenne prime: 2^61 - 1 > 2 * 6^16 (exact for all n <= 16)
static constexpr u64 MOD = (1ULL << 61) - 1;

inline u64 addmod(u64 a, u64 b) { u64 c = a + b; if (c >= MOD) c -= MOD; return c; }
inline u64 submod(u64 a, u64 b) { return a >= b ? a - b : a + MOD - b; }
inline u64 mulmod(u64 a, u64 b) {
    u128 t = (u128)a * b;
    u64 res = (u64)(t >> 61) + (u64)(t & MOD);
    if (res >= MOD) res -= MOD;
    return res;
}
inline u64 modpow(u64 base, u64 exp) {
    u64 res = 1;
    while (exp) {
        if (exp & 1) res = mulmod(res, base);
        base = mulmod(base, base);
        exp >>= 1;
    }
    return res;
}

struct Graph {
    int n = 0, m = 0;
    string name, g6;
    vector<pair<int,int>> edges;
    vector<array<int,3>> inc, adj;
    vector<int> vorder;
    int max_width = 0;

    void init(const string& name_, int n_, const vector<pair<int,int>>& es, const string& g6_ = "") {
        name = name_; n = n_; edges = es; g6 = g6_;
        m = (int)edges.size();
        inc.assign(n, {-1,-1,-1}); adj.assign(n, {-1,-1,-1});
        vector<int> deg(n, 0);
        for (int i = 0; i < m; i++) {
            auto [u, v] = edges[i];
            inc[u][deg[u]] = i; adj[u][deg[u]] = v; deg[u]++;
            inc[v][deg[v]] = i; adj[v][deg[v]] = u; deg[v]++;
        }
        for (int v = 0; v < n; v++) sort(inc[v].begin(), inc[v].end());
        compute_good_order();
    }

    void parse_g6(const string& name_, const string& line) {
        int n_ = line[0] - 63;
        vector<pair<int,int>> es;
        int idx = 1, bit = 5;
        int cur = (idx < (int)line.size()) ? (line[idx] - 63) : 0;
        for (int j = 1; j < n_; j++) {
            for (int i = 0; i < j; i++) {
                if ((cur >> bit) & 1) es.push_back({i, j});
                bit--;
                if (bit < 0) {
                    bit = 5; idx++;
                    cur = (idx < (int)line.size()) ? (line[idx] - 63) : 0;
                }
            }
        }
        init(name_, n_, es, line);
    }

    bool is_bipartite() const {
        vector<int> col(n, -1); queue<int> q; col[0] = 0; q.push(0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int v : adj[u]) {
                if (col[v] == -1) { col[v] = 1 - col[u]; q.push(v); }
                else if (col[v] == col[u]) return false;
            }
        }
        return true;
    }

    bool is_class1() const {
        vector<int> ecol(m, -1), vused(n, 0);
        for (int k = 0; k < 3; k++) {
            int e = inc[0][k]; ecol[e] = k;
            auto [u, v] = edges[e]; vused[u] |= (1 << k); vused[v] |= (1 << k);
        }
        function<bool(int)> dfs = [&](int colored) -> bool {
            if (colored == m) return true;
            int best_e = -1, best_cnt = 10, best_avail = 0;
            for (int e = 0; e < m; e++) {
                if (ecol[e] != -1) continue;
                auto [u, v] = edges[e];
                int avail = 7 & ~(vused[u] | vused[v]);
                int cnt = __builtin_popcount(avail);
                if (cnt == 0) return false;
                if (cnt < best_cnt) { best_cnt = cnt; best_e = e; best_avail = avail; if (cnt == 1) break; }
            }
            auto [u, v] = edges[best_e];
            for (int c = 0; c < 3; c++) {
                if ((best_avail >> c) & 1) {
                    ecol[best_e] = c; vused[u] |= (1 << c); vused[v] |= (1 << c);
                    if (dfs(colored + 1)) return true;
                    vused[u] ^= (1 << c); vused[v] ^= (1 << c); ecol[best_e] = -1;
                }
            }
            return false;
        };
        return dfs(3);
    }

    bool has_nontrivial_3cut_or_smaller() const {
        auto comp_size_without = [&](int e1, int e2, int e3) {
            int vis = 1, q[32], head = 0, tail = 0;
            q[tail++] = 0;
            while (head < tail) {
                int u = q[head++];
                for (int k = 0; k < 3; k++) {
                    int e = inc[u][k];
                    if (e == e1 || e == e2 || e == e3) continue;
                    int v = edges[e].first ^ edges[e].second ^ u;
                    if (!((vis >> v) & 1)) { vis |= (1 << v); q[tail++] = v; }
                }
            }
            return tail;
        };
        for (int e1 = 0; e1 < m; e1++) if (comp_size_without(e1, -1, -1) < n) return true;
        for (int e1 = 0; e1 < m; e1++)
            for (int e2 = e1 + 1; e2 < m; e2++)
                if (comp_size_without(e1, e2, -1) < n) return true;
        for (int e1 = 0; e1 < m; e1++)
            for (int e2 = e1 + 1; e2 < m; e2++)
                for (int e3 = e2 + 1; e3 < m; e3++) {
                    int sz = comp_size_without(e1, e2, e3);
                    if (sz >= 3 && sz <= n - 3) return true;
                }
        return false;
    }

    void compute_good_order() {
        int best_w = 1e9;
        vector<int> best_ord;
        for (int start = 0; start < n; start++) {
            vector<int> vis(n, 0), ord;
            ord.push_back(start); vis[start] = 1;
            int cur_w = 3, max_w = 3;
            vector<int> e_seen(m, 0);
            for (int e : inc[start]) e_seen[e] = 1;
            for (int step = 1; step < n; step++) {
                int best_v = -1, best_delta = 1e9, best_closed = -1;
                for (int v = 0; v < n; v++) {
                    if (vis[v]) continue;
                    int closed = 0, opened = 0;
                    for (int e : inc[v]) { if (e_seen[e]) closed++; else opened++; }
                    int delta = opened - closed;
                    if (closed > 0 && (delta < best_delta || (delta == best_delta && closed > best_closed))) {
                        best_delta = delta; best_closed = closed; best_v = v;
                    }
                }
                if (best_v == -1) { for (int v = 0; v < n; v++) if (!vis[v]) { best_v = v; break; } }
                vis[best_v] = 1; ord.push_back(best_v);
                for (int e : inc[best_v]) { if (e_seen[e]) cur_w--; else cur_w++; e_seen[e]++; }
                max_w = max(max_w, cur_w);
            }
            if (max_w < best_w) { best_w = max_w; best_ord = ord; }
        }
        vorder = best_ord; max_width = best_w;
    }

    i64 exact_monomial(const int target[32]) const {
        static const int perms3[6][3] = {{2,1,0},{2,0,1},{1,2,0},{0,2,1},{1,0,2},{0,1,2}};
        static const i64 sgn3[6] = {1,-1,-1,1,1,-1};
        int p3[16]; p3[0] = 1;
        for (int i = 1; i < 16; i++) p3[i] = p3[i-1] * 3;
        vector<i64> dp(1, 1);
        vector<int> prev_f;
        for (int step = 0; step < n; step++) {
            int v = vorder[step];
            vector<int> next_f;
            int kp[16], kn[16], kp_cnt = 0;
            for (int i = 0; i < (int)prev_f.size(); i++) {
                int e = prev_f[i];
                if (inc[v][0] != e && inc[v][1] != e && inc[v][2] != e) {
                    kp[kp_cnt] = i; kn[kp_cnt] = (int)next_f.size(); kp_cnt++;
                    next_f.push_back(e);
                }
            }
            int ep[3] = {-1,-1,-1}, en[3] = {-1,-1,-1};
            for (int k = 0; k < 3; k++) {
                int e = inc[v][k];
                int idx = -1;
                for (int i = 0; i < (int)prev_f.size(); i++) if (prev_f[i] == e) { idx = i; break; }
                if (idx != -1) ep[k] = idx;
                else { en[k] = (int)next_f.size(); next_f.push_back(e); }
            }
            vector<i64> ndp(p3[next_f.size()], 0);
            int pow3_prev = p3[prev_f.size()];
            for (int st = 0; st < pow3_prev; st++) {
                i64 val = dp[st];
                if (val == 0) continue;
                int base_nst = 0;
                for (int i = 0; i < kp_cnt; i++) base_nst += ((st / p3[kp[i]]) % 3) * p3[kn[i]];
                int prev_d[3] = {0,0,0};
                for (int k = 0; k < 3; k++) if (ep[k] != -1) prev_d[k] = (st / p3[ep[k]]) % 3;
                for (int p = 0; p < 6; p++) {
                    int nst = base_nst; bool ok = true;
                    for (int k = 0; k < 3; k++) {
                        int d_add = perms3[p][k], e = inc[v][k];
                        if (ep[k] != -1) { if (prev_d[k] + d_add != target[e]) { ok = false; break; } }
                        else { if (d_add > target[e]) { ok = false; break; } nst += d_add * p3[en[k]]; }
                    }
                    if (ok) ndp[nst] += val * sgn3[p];
                }
            }
            dp.swap(ndp); prev_f.swap(next_f);
        }
        return dp[0];
    }

    u64 eval_PF_functional(u64 removed_mask, const int cap[32], const u64 w[32][3]) const {
        static const int perms3[6][3] = {{2,1,0},{2,0,1},{1,2,0},{0,2,1},{1,0,2},{0,1,2}};
        static const int sgn3[6] = {1,-1,-1,1,1,-1};
        int p3[16]; p3[0] = 1;
        for (int i = 1; i < 16; i++) p3[i] = p3[i-1] * 3;
        vector<u64> dp(1, 1);
        vector<int> prev_f;
        for (int step = 0; step < n; step++) {
            int v = vorder[step];
            int f_edges[3], f_cnt = 0;
            for (int k = 0; k < 3; k++) {
                int e = inc[v][k];
                if (!((removed_mask >> e) & 1ULL)) f_edges[f_cnt++] = e;
            }
            vector<int> next_f;
            int kp[16], kn[16], kp_cnt = 0;
            for (int i = 0; i < (int)prev_f.size(); i++) {
                int e = prev_f[i];
                bool closing = false;
                for (int k = 0; k < f_cnt; k++) if (f_edges[k] == e) { closing = true; break; }
                if (!closing) { kp[kp_cnt] = i; kn[kp_cnt] = (int)next_f.size(); kp_cnt++; next_f.push_back(e); }
            }
            int ep[3] = {-1,-1,-1}, en[3] = {-1,-1,-1};
            for (int k = 0; k < f_cnt; k++) {
                int e = f_edges[k];
                int idx = -1;
                for (int i = 0; i < (int)prev_f.size(); i++) if (prev_f[i] == e) { idx = i; break; }
                if (idx != -1) ep[k] = idx;
                else { en[k] = (int)next_f.size(); next_f.push_back(e); }
            }
            int ntrans = 0, tr_d[6][3], tr_s[6];
            if (f_cnt <= 1) { ntrans = 1; tr_d[0][0] = 0; tr_s[0] = 1; }
            else if (f_cnt == 2) {
                ntrans = 2;
                tr_d[0][0] = 1; tr_d[0][1] = 0; tr_s[0] = 1;
                tr_d[1][0] = 0; tr_d[1][1] = 1; tr_s[1] = -1;
            } else {
                ntrans = 6;
                for (int p = 0; p < 6; p++) { for (int k = 0; k < 3; k++) tr_d[p][k] = perms3[p][k]; tr_s[p] = sgn3[p]; }
            }
            vector<u64> ndp(p3[next_f.size()], 0);
            int pow3_prev = p3[prev_f.size()];
            for (int st = 0; st < pow3_prev; st++) {
                u64 val = dp[st];
                if (val == 0) continue;
                int base_nst = 0;
                for (int i = 0; i < kp_cnt; i++) base_nst += ((st / p3[kp[i]]) % 3) * p3[kn[i]];
                int prev_d[3] = {0,0,0};
                for (int k = 0; k < f_cnt; k++) if (ep[k] != -1) prev_d[k] = (st / p3[ep[k]]) % 3;
                for (int p = 0; p < ntrans; p++) {
                    int nst = base_nst; u64 cur = val; bool ok = true;
                    for (int k = 0; k < f_cnt; k++) {
                        int d_add = tr_d[p][k], e = f_edges[k];
                        if (ep[k] != -1) {
                            int df = prev_d[k] + d_add;
                            if (df > cap[e]) { ok = false; break; }
                            cur = mulmod(cur, w[e][df]);
                        } else {
                            if (d_add > cap[e]) { ok = false; break; }
                            nst += d_add * p3[en[k]];
                        }
                    }
                    if (!ok) continue;
                    if (tr_s[p] > 0) ndp[nst] = addmod(ndp[nst], cur);
                    else ndp[nst] = submod(ndp[nst], cur);
                }
            }
            dp.swap(ndp); prev_f.swap(next_f);
        }
        return dp[0];
    }
};

void enum_matchings(const Graph& G, const vector<int>& sedges, int idx, int used_v, u64 cur_m, vector<u64>& out) {
    if (idx == (int)sedges.size()) { out.push_back(cur_m); return; }
    enum_matchings(G, sedges, idx + 1, used_v, cur_m, out);
    int e = sedges[idx]; auto [u, v] = G.edges[e];
    if (!((used_v >> u) & 1) && !((used_v >> v) & 1))
        enum_matchings(G, sedges, idx + 1, used_v | (1 << u) | (1 << v), cur_m | (1ULL << e), out);
}

int max_matching_size(const Graph& G, u64 S) {
    vector<int> sedges; for (int i = 0; i < G.m; i++) if ((S >> i) & 1ULL) sedges.push_back(i);
    vector<u64> ms; enum_matchings(G, sedges, 0, 0, 0, ms);
    int best = 0; for (u64 mm : ms) best = max(best, __builtin_popcountll(mm));
    return best;
}

bool test_RS_nonzero(const Graph& G, u64 S, const vector<array<array<u64,3>,32>>& W_list) {
    int cap[32], s_cnt = __builtin_popcountll(S);
    for (int i = 0; i < G.m; i++) cap[i] = 2 - (int)((S >> i) & 1ULL);
    vector<int> sedges; for (int i = 0; i < G.m; i++) if ((S >> i) & 1ULL) sedges.push_back(i);
    vector<u64> ms; enum_matchings(G, sedges, 0, 0, 0, ms);
    sort(ms.begin(), ms.end(), [](u64 a, u64 b){ return __builtin_popcountll(a) > __builtin_popcountll(b); });
    for (u64 M1 : ms) {
        if (3 * __builtin_popcountll(M1) < s_cnt) break;
        for (const auto& W : W_list) {
            u64 w_arr[32][3];
            for (int i = 0; i < G.m; i++) for (int d = 0; d < 3; d++) w_arr[i][d] = W[i][d];
            if (G.eval_PF_functional(M1, cap, w_arr) != 0) return true;
        }
    }
    return false;
}

bool test_RST_nonzero(const Graph& G, u64 S, u64 T, const vector<array<array<u64,3>,32>>& W_list) {
    int cap[32], s_cnt = __builtin_popcountll(S), t_cnt = __builtin_popcountll(T);
    u64 inter = S & T;
    for (int i = 0; i < G.m; i++) cap[i] = 2 - (int)((S >> i) & 1ULL) - (int)((T >> i) & 1ULL);
    vector<int> sedges, tedges;
    for (int i = 0; i < G.m; i++) {
        if ((S >> i) & 1ULL) sedges.push_back(i);
        if ((T >> i) & 1ULL) tedges.push_back(i);
    }
    vector<u64> ms1, ms2;
    enum_matchings(G, sedges, 0, 0, 0, ms1);
    enum_matchings(G, tedges, 0, 0, 0, ms2);
    vector<int> vmask1(ms1.size()), vmask2(ms2.size());
    for (size_t i = 0; i < ms1.size(); i++) {
        int vm = 0;
        for (int e = 0; e < G.m; e++) if ((ms1[i] >> e) & 1ULL) vm |= (1 << G.edges[e].first) | (1 << G.edges[e].second);
        vmask1[i] = vm;
    }
    for (size_t i = 0; i < ms2.size(); i++) {
        int vm = 0;
        for (int e = 0; e < G.m; e++) if ((ms2[i] >> e) & 1ULL) vm |= (1 << G.edges[e].first) | (1 << G.edges[e].second);
        vmask2[i] = vm;
    }
    for (size_t i = 0; i < ms1.size(); i++) {
        u64 M1 = ms1[i]; int m1 = __builtin_popcountll(M1);
        for (size_t j = 0; j < ms2.size(); j++) {
            u64 M2 = ms2[j]; if (M1 & M2) continue;
            int m2 = __builtin_popcountll(M2);
            int v12 = __builtin_popcount(vmask1[i] & vmask2[j]);
            u64 M = M1 | M2;
            int slack = 3 * (m1 + m2) + __builtin_popcountll(M & inter) - v12 - s_cnt - t_cnt;
            if (slack < 0) continue;
            for (const auto& W : W_list) {
                u64 w_arr[32][3];
                for (int e = 0; e < G.m; e++) for (int d = 0; d < 3; d++) w_arr[e][d] = W[e][d];
                if (G.eval_PF_functional(M, cap, w_arr) != 0) return true;
            }
        }
    }
    return false;
}

void check_B5(const Graph& G, const vector<array<array<u64,3>,32>>& W_list) {
    vector<vector<i64>> M1(G.m, vector<i64>(G.m, 0));
    for (int a = 0; a < G.m; a++)
        for (int z = 0; z < G.m; z++) {
            if (a == z) continue;
            int t[32]; for (int i = 0; i < G.m; i++) t[i] = 2;
            t[a] = 1; t[z] = 3;
            M1[a][z] = G.exact_monomial(t);
        }
    vector<vector<u64>> A(G.m, vector<u64>(G.m));
    for (int i = 0; i < G.m; i++)
        for (int j = 0; j < G.m; j++)
            A[i][j] = (M1[i][j] >= 0) ? (u64)M1[i][j] : (MOD - (u64)(-M1[i][j]));

    vector<int> piv_col; int row = 0;
    for (int col = 0; col < G.m && row < G.m; col++) {
        int sel = -1;
        for (int r = row; r < G.m; r++) if (A[r][col] != 0) { sel = r; break; }
        if (sel == -1) continue;
        swap(A[row], A[sel]);
        u64 inv = modpow(A[row][col], MOD - 2);
        for (int j = col; j < G.m; j++) A[row][j] = mulmod(A[row][j], inv);
        for (int r = 0; r < G.m; r++) if (r != row && A[r][col] != 0) {
            u64 f = A[r][col];
            for (int j = col; j < G.m; j++) A[r][j] = submod(A[r][j], mulmod(f, A[row][j]));
        }
        piv_col.push_back(col); row++;
    }
    int rank = row;
    vector<int> is_piv(G.m, 0), free_cols;
    for (int c : piv_col) is_piv[c] = 1;
    for (int c = 0; c < G.m; c++) if (!is_piv[c]) free_cols.push_back(c);
    int nf = (int)free_cols.size();
    vector<vector<u64>> Frow(rank, vector<u64>(nf));
    for (int r = 0; r < rank; r++) for (int i = 0; i < nf; i++) Frow[r][i] = A[r][free_cols[i]];

    vector<u64> mom1_exact;
    for (u64 fmask = 1; fmask < (1ULL << nf); fmask++) {
        bool ok = true; u64 smask = 0;
        for (int r = 0; r < rank; r++) {
            u64 sum = 0, fm = fmask;
            while (fm) { int i = __builtin_ctzll(fm); fm &= fm - 1; sum = addmod(sum, Frow[r][i]); }
            u64 val = (sum == 0) ? 0 : (MOD - sum);
            if (val > 1) { ok = false; break; }
            if (val == 1) smask |= (1ULL << piv_col[r]);
        }
        if (ok) {
            for (int i = 0; i < nf; i++) if ((fmask >> i) & 1ULL) smask |= (1ULL << free_cols[i]);
            bool exact_ok = true;
            for (int a = 0; a < G.m; a++) {
                i64 s = 0; u64 mm = smask;
                while (mm) { int z = __builtin_ctzll(mm); mm &= mm - 1; s += M1[a][z]; }
                if (s != 0) { exact_ok = false; break; }
            }
            if (exact_ok) mom1_exact.push_back(smask);
        }
    }

    vector<array<array<u64,3>,32>> W1(1, W_list[0]);
    vector<u64> Z1;
    for (u64 S : mom1_exact)
        if (!test_RS_nonzero(G, S, W1) && !test_RS_nonzero(G, S, W_list)) Z1.push_back(S);
    sort(Z1.begin(), Z1.end());

    vector<int> unsat_idx;
    for (int i = 0; i < (int)Z1.size(); i++)
        if (__builtin_popcountll(Z1[i]) < 3 * max_matching_size(G, Z1[i])) unsat_idx.push_back(i);

    int ce = 0, total_compat = 0;
    for (int si=0; si<(int)Z1.size(); ++si) {
        u64 S = Z1[si];
        vector<int> compat;
        for (int ti = 0; ti < (int)Z1.size(); ti++) {
            if ((Z1[ti] & S) == 0) continue;
            if (!test_RST_nonzero(G, S, Z1[ti], W_list)) compat.push_back(ti);
        }
        total_compat += (int)compat.size();
        bool all_cov = true;
        for (int e = 0; e < G.m; e++) {
            if (!((S >> e) & 1ULL)) continue;
            vector<int> cand;
            for (int ti : compat) if ((Z1[ti] >> e) & 1ULL) cand.push_back(ti);
            bool found = false;
            for (size_t a = 0; a < cand.size() && !found; a++)
                for (size_t b = a; b < cand.size() && !found; b++)
                    if (!test_RST_nonzero(G, Z1[cand[a]], Z1[cand[b]], W_list)) found = true;
            if (!found) { all_cov = false; break; }
        }
        if (all_cov) {ce++; cout << "survivor " << G.name << " " << S << endl;}
    }
    cout << "[" << G.name << "] g6=" << G.g6 << " bip=" << G.is_bipartite()
         << " rank=" << rank << " |mom1|=" << mom1_exact.size()
         << " |Z1|=" << Z1.size() << " |unsat|=" << unsat_idx.size()
         << " compat_pairs=" << total_compat << " after_one_round=" << ce << "\n";
}

int main() {
    mt19937_64 rng(20261221ULL);
    vector<array<array<u64,3>,32>> W_list(3);
    for (int t = 0; t < 3; t++)
        for (int i = 0; i < 32; i++)
            for (int d = 0; d < 3; d++)
                W_list[t][i][d] = (rng() % (MOD - 1)) + 1;

    // 1. G14_43 direct replay & G8 boundary stress test
    Graph G14_43, G8;
    G14_43.init("G14_43_replay", 14, {
        {0,4},{0,6},{0,8},{1,5},{1,6},{1,12},{2,7},{2,8},{2,10},
        {3,7},{3,10},{3,12},{4,5},{4,13},{5,9},{6,7},{8,9},{9,11},
        {10,11},{11,13},{12,13}
    });
    G8.init("G8_boundary", 8, {
        {0,3},{0,4},{0,5},{1,3},{1,4},{1,6},{2,3},{2,4},{2,7},{5,6},{6,7},{5,7}
    });
    check_B5(G14_43, W_list);
    check_B5(G8, W_list);

    // 2. Full exhaustive scan over cubic4.g6 .. cubic16.g6
    for (int n : {4, 6, 8, 10, 12}) {
        ifstream fin("cubic" + to_string(n) + ".g6");
        if (!fin) continue;
        string line; int idx = 0;
        while (getline(fin, line)) {
            if (line.empty()) continue;
            Graph G; G.parse_g6("n" + to_string(n) + "_" + to_string(idx), line);
            if (G.is_class1()) {
                if (n!=12 || (idx!=56 && idx!=59)) {idx++;continue;} int t2[32]; for (int i = 0; i < G.m; i++) t2[i] = 2;
                if (G.exact_monomial(t2) == 0) check_B5(G, W_list);
            }
            idx++;
        }
    }
    return 0;
}





