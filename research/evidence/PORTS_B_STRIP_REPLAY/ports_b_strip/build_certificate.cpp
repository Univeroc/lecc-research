#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <sstream>
#include <string>
#include <sys/resource.h>
#include <tuple>
#include <unordered_map>
#include <vector>

using namespace std;

static int pow3[7] = {1, 3, 9, 27, 81, 243, 729};

struct OrbitTable {
    int num_orbits;
    vector<int> tuple_to_orbit;
    vector<vector<int>> orbit_tuples;
    vector<string> orbit_canon_str;
};

static OrbitTable orbit_tables[7];

void init_orbit_tables() {
    for (int k = 0; k <= 6; ++k) {
        OrbitTable &ot = orbit_tables[k];
        ot.tuple_to_orbit.assign(pow3[k], -1);
        map<vector<int>, int> canon_to_id;
        for (int idx = 0; idx < pow3[k]; ++idx) {
            int tmp = idx;
            int cnt[3] = {0, 0, 0};
            vector<int> dig(k);
            for (int i = k - 1; i >= 0; --i) {
                dig[i] = tmp % 3;
                cnt[dig[i]]++;
                tmp /= 3;
            }
            if ((cnt[0] & 1) != (cnt[1] & 1) || (cnt[1] & 1) != (cnt[2] & 1)) {
                continue;
            }
            int mp[3] = {-1, -1, -1};
            int nxt = 0;
            vector<int> c(k);
            for (int i = 0; i < k; ++i) {
                if (mp[dig[i]] == -1) mp[dig[i]] = nxt++;
                c[i] = mp[dig[i]];
            }
            int oid;
            auto it = canon_to_id.find(c);
            if (it == canon_to_id.end()) {
                oid = (int)ot.orbit_tuples.size();
                canon_to_id[c] = oid;
                ot.orbit_tuples.push_back({});
                string s;
                for (int x : c) s.push_back('0' + x);
                ot.orbit_canon_str.push_back(s);
            } else {
                oid = it->second;
            }
            ot.tuple_to_orbit[idx] = oid;
            ot.orbit_tuples[oid].push_back(idx);
        }
        ot.num_orbits = (int)ot.orbit_tuples.size();
    }
}

struct State {
    uint8_t p, q;
    uint32_t rel_mask;
    uint32_t part_code;
    uint16_t wire_code;

    bool operator==(const State &o) const {
        return p == o.p && q == o.q && rel_mask == o.rel_mask &&
               part_code == o.part_code && wire_code == o.wire_code;
    }
    bool operator<(const State &o) const {
        if (p != o.p) return p < o.p;
        if (q != o.q) return q < o.q;
        if (rel_mask != o.rel_mask) return rel_mask < o.rel_mask;
        if (part_code != o.part_code) return part_code < o.part_code;
        return wire_code < o.wire_code;
    }
};

struct StateHash {
    size_t operator()(const State &s) const {
        uint64_t h = ((uint64_t)s.p << 60) | ((uint64_t)s.q << 56) |
                     ((uint64_t)s.wire_code << 48) | ((uint64_t)s.part_code << 31) ^
                     (uint64_t)s.rel_mask;
        h ^= h >> 33;
        h *= 0xff51afd7ed558ccdULL;
        h ^= h >> 33;
        h *= 0xc4ceb9fe1a85ec53ULL;
        h ^= h >> 33;
        return (size_t)h;
    }
};

uint32_t canonical_part(const int *raw, int k) {
    int mp[16];
    for (int i = 0; i < 16; ++i) mp[i] = -1;
    int nxt = 0;
    uint32_t code = 0;
    for (int i = 0; i < k; ++i) {
        int r = raw[i];
        if (mp[r] == -1) mp[r] = nxt++;
        code |= ((uint32_t)mp[r] << (3 * i));
    }
    return code;
}

static const int perms[4][6][3] = {
    {{0, 0, 0}},
    {{0, 0, 0}},
    {{0, 1, 0}, {1, 0, 0}},
    {{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}}
};
static const int fact[4] = {1, 1, 2, 6};

State permute_state(const State &s, const int *permL, const int *permR) {
    int p = s.p, q = s.q, k = p + q;
    State res;
    res.p = s.p;
    res.q = s.q;

    int new_to_old[6];
    for (int i = 0; i < p; ++i) new_to_old[i] = permL[i];
    for (int j = 0; j < q; ++j) new_to_old[p + j] = p + permR[j];

    int invR[3] = {0, 0, 0};
    for (int j = 0; j < q; ++j) invR[permR[j]] = j;

    uint16_t wcode = 0;
    for (int i = 0; i < p; ++i) {
        int old_l = permL[i];
        int old_r = (s.wire_code >> (2 * old_l)) & 3;
        int new_r = (old_r == 3) ? 3 : invR[old_r];
        wcode |= (uint16_t)(new_r << (2 * i));
    }
    res.wire_code = wcode;

    int raw_part[6];
    for (int i = 0; i < k; ++i) {
        raw_part[i] = (s.part_code >> (3 * new_to_old[i])) & 7;
    }
    res.part_code = canonical_part(raw_part, k);

    const OrbitTable &ot = orbit_tables[k];
    uint32_t new_rel = 0;
    uint32_t mask = s.rel_mask;
    while (mask) {
        int oid = __builtin_ctz(mask);
        mask &= mask - 1;
        int tup = ot.orbit_tuples[oid][0];
        int dig[6];
        for (int i = k - 1; i >= 0; --i) {
            dig[i] = tup % 3;
            tup /= 3;
        }
        int ntup = 0;
        for (int i = 0; i < k; ++i) ntup = ntup * 3 + dig[new_to_old[i]];
        int noid = ot.tuple_to_orbit[ntup];
        new_rel |= (1u << noid);
    }
    res.rel_mask = new_rel;
    return res;
}

struct CanonResult {
    State st;
    int il, ir; // permutation indices such that permute_state(orig, perms[p][il], perms[q][ir]) == st
};

CanonResult canonicalize_LR_with_perm(const State &s) {
    CanonResult best{s, 0, 0};
    for (int il = 0; il < fact[s.p]; ++il) {
        for (int ir = 0; ir < fact[s.q]; ++ir) {
            if (il == 0 && ir == 0) continue;
            State cand = permute_state(s, perms[s.p][il], perms[s.q][ir]);
            if (cand < best.st) {
                best.st = cand;
                best.il = il;
                best.ir = ir;
            }
        }
    }
    return best;
}

CanonResult canonicalize_R_with_perm(const State &s) {
    CanonResult best{s, 0, 0};
    for (int ir = 1; ir < fact[s.q]; ++ir) {
        State cand = permute_state(s, perms[s.p][0], perms[s.q][ir]);
        if (cand < best.st) {
            best.st = cand;
            best.ir = ir;
        }
    }
    return best;
}

struct BoolMat {
    uint32_t row[27];
};

BoolMat state_to_mat(const State &s) {
    BoolMat m;
    memset(&m, 0, sizeof(m));
    int p = s.p, q = s.q, k = p + q;
    int pq = pow3[q];
    const OrbitTable &ot = orbit_tables[k];
    uint32_t mask = s.rel_mask;
    while (mask) {
        int oid = __builtin_ctz(mask);
        mask &= mask - 1;
        for (int tup : ot.orbit_tuples[oid]) {
            int cL = tup / pq;
            int cR = tup % pq;
            m.row[cL] |= (1u << cR);
        }
    }
    return m;
}

bool compose_states(const State &A, const BoolMat &mA,
                    const State &B, const BoolMat &mB, State &out) {
    int p = A.p, r = A.q, q = B.q;
    int total = p + r + q;
    int parent[9];
    for (int i = 0; i < total; ++i) parent[i] = i;
    auto find_root = [&](int x) {
        while (parent[x] != x) {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        return x;
    };
    auto unite = [&](int a, int b) {
        a = find_root(a);
        b = find_root(b);
        if (a != b) parent[a] = b;
    };

    int first_in_block[8];
    for (int i = 0; i < 8; ++i) first_in_block[i] = -1;
    for (int i = 0; i < p + r; ++i) {
        int blk = (A.part_code >> (3 * i)) & 7;
        if (first_in_block[blk] == -1) first_in_block[blk] = i;
        else unite(first_in_block[blk], i);
    }

    for (int i = 0; i < 8; ++i) first_in_block[i] = -1;
    for (int i = 0; i < r + q; ++i) {
        int blk = (B.part_code >> (3 * i)) & 7;
        if (first_in_block[blk] == -1) first_in_block[blk] = p + i;
        else unite(first_in_block[blk], p + i);
    }

    bool has_ext[9] = {false};
    for (int i = 0; i < p; ++i) has_ext[find_root(i)] = true;
    for (int j = 0; j < q; ++j) has_ext[find_root(p + r + j)] = true;
    for (int m = 0; m < r; ++m) {
        if (!has_ext[find_root(p + m)]) return false;
    }

    int np = pow3[p], nq = pow3[q];
    uint32_t prod[27];
    bool any = false;
    for (int cL = 0; cL < np; ++cL) {
        uint32_t acc = 0;
        uint32_t rowA = mA.row[cL];
        while (rowA) {
            int cM = __builtin_ctz(rowA);
            rowA &= rowA - 1;
            acc |= mB.row[cM];
        }
        prod[cL] = acc;
        if (acc) any = true;
    }
    if (!any) return false;

    int k = p + q;
    const OrbitTable &ot = orbit_tables[k];
    uint32_t rel_mask = 0;
    for (int cL = 0; cL < np; ++cL) {
        uint32_t mask = prod[cL];
        while (mask) {
            int cR = __builtin_ctz(mask);
            mask &= mask - 1;
            int tup = cL * nq + cR;
            int oid = ot.tuple_to_orbit[tup];
            if (oid < 0) {
                cerr << "ERROR: non-parity tuple!\n";
                exit(1);
            }
            rel_mask |= (1u << oid);
        }
    }

    int raw_part[6];
    for (int i = 0; i < p; ++i) raw_part[i] = find_root(i);
    for (int j = 0; j < q; ++j) raw_part[p + j] = find_root(p + r + j);

    uint16_t wcode = 0;
    for (int i = 0; i < p; ++i) {
        int m = (A.wire_code >> (2 * i)) & 3;
        int rb = 3;
        if (m < 3) rb = (B.wire_code >> (2 * m)) & 3;
        wcode |= (uint16_t)(rb << (2 * i));
    }

    out.p = (uint8_t)p;
    out.q = (uint8_t)q;
    out.rel_mask = rel_mask;
    out.part_code = canonical_part(raw_part, k);
    out.wire_code = wcode;
    return true;
}

// Explicit multigraph representation for strips/atoms
struct StripGraph {
    int n;
    int p, q;
    vector<pair<int, int>> int_edges; // (u, v)
    vector<int> left_attach;  // size p: vertex 0..n-1, or -1 if through-wire
    vector<int> right_attach; // size q: vertex 0..n-1, or -1 if through-wire
    vector<pair<int, int>> wires; // (left_port, right_port)
    State state;
};

StripGraph permute_graph(const StripGraph &g, const int *permL, const int *permR) {
    StripGraph res;
    res.n = g.n;
    res.p = g.p;
    res.q = g.q;
    res.int_edges = g.int_edges;
    res.left_attach.resize(g.p);
    res.right_attach.resize(g.q);
    for (int i = 0; i < g.p; ++i) res.left_attach[i] = g.left_attach[permL[i]];
    for (int j = 0; j < g.q; ++j) res.right_attach[j] = g.right_attach[permR[j]];

    int invL[3] = {0, 0, 0}, invR[3] = {0, 0, 0};
    for (int i = 0; i < g.p; ++i) invL[permL[i]] = i;
    for (int j = 0; j < g.q; ++j) invR[permR[j]] = j;
    for (auto [l, r] : g.wires) {
        res.wires.push_back({invL[l], invR[r]});
    }
    sort(res.wires.begin(), res.wires.end());
    res.state = permute_state(g.state, permL, permR);
    return res;
}

StripGraph glue_graphs(const StripGraph &A, const StripGraph &B) {
    StripGraph res;
    int offset = A.n;
    res.n = A.n + B.n;
    res.p = A.p;
    res.q = B.q;
    res.int_edges = A.int_edges;
    for (auto [u, v] : B.int_edges) {
        res.int_edges.push_back({u + offset, v + offset});
    }
    res.left_attach = A.left_attach;
    res.right_attach.resize(B.q);
    for (int j = 0; j < B.q; ++j) {
        res.right_attach[j] = (B.right_attach[j] == -1) ? -1 : (B.right_attach[j] + offset);
    }

    // Build wire lookups
    int a_l_to_r[3] = {-1, -1, -1}, a_r_to_l[3] = {-1, -1, -1};
    for (auto [l, r] : A.wires) { a_l_to_r[l] = r; a_r_to_l[r] = l; }
    int b_l_to_r[3] = {-1, -1, -1}, b_r_to_l[3] = {-1, -1, -1};
    for (auto [l, r] : B.wires) { b_l_to_r[l] = r; b_r_to_l[r] = l; }

    int r = A.q;
    for (int m = 0; m < r; ++m) {
        int va = A.right_attach[m];
        int vb = (B.left_attach[m] == -1) ? -1 : (B.left_attach[m] + offset);
        if (va != -1 && vb != -1) {
            res.int_edges.push_back({min(va, vb), max(va, vb)});
        } else if (va == -1 && vb != -1) {
            int lp = a_r_to_l[m];
            res.left_attach[lp] = vb;
        } else if (va != -1 && vb == -1) {
            int rp = b_l_to_r[m];
            res.right_attach[rp] = va;
        } else {
            int lp = a_r_to_l[m];
            int rp = b_l_to_r[m];
            res.wires.push_back({lp, rp});
        }
    }
    sort(res.wires.begin(), res.wires.end());
    sort(res.int_edges.begin(), res.int_edges.end());
    res.state = {(uint8_t)res.p, (uint8_t)res.q, 0, 0, 0};
    return res;
}

void generate_atoms(vector<StripGraph> &all_atoms, array<int, 5> &count_by_n) {
    count_by_n = {0, 0, 0, 0, 0};
    // n = 0
    for (int p = 0; p <= 3; ++p) {
        for (int ip = 0; ip < fact[p]; ++ip) {
            StripGraph ag;
            ag.n = 0; ag.p = p; ag.q = p;
            ag.left_attach.assign(p, -1);
            ag.right_attach.assign(p, -1);
            uint16_t wcode = 0;
            int raw_part[6];
            for (int i = 0; i < p; ++i) {
                int j = perms[p][ip][i];
                ag.wires.push_back({i, j});
                wcode |= (uint16_t)(j << (2 * i));
                raw_part[i] = i;
                raw_part[p + j] = i;
            }
            int k = 2 * p;
            const OrbitTable &ot = orbit_tables[k];
            uint32_t rel_mask = 0;
            int ncomb = pow3[p];
            for (int c = 0; c < ncomb; ++c) {
                int dig[6] = {0};
                int tmp = c;
                for (int i = p - 1; i >= 0; --i) {
                    int col = tmp % 3; tmp /= 3;
                    dig[i] = col;
                    dig[p + perms[p][ip][i]] = col;
                }
                int tup = 0;
                for (int i = 0; i < k; ++i) tup = tup * 3 + dig[i];
                rel_mask |= (1u << ot.tuple_to_orbit[tup]);
            }
            ag.state = {(uint8_t)p, (uint8_t)p, rel_mask, canonical_part(raw_part, k), wcode};
            all_atoms.push_back(std::move(ag));
            count_by_n[0]++;
        }
    }

    // n in 1..4
    for (int n = 1; n <= 4; ++n) {
        int d[4] = {0};
        auto enum_d = [&](auto &self, int idx, int max_d, int sum_d) -> void {
            if (idx == n) {
                int k = sum_d;
                if (k == 0 || k > 6 || ((3 * n - k) & 1)) return;
                int rdeg[4];
                for (int v = 0; v < n; ++v) rdeg[v] = 3 - d[v];

                int pairs[6][2];
                int npairs = 0;
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v) {
                        pairs[npairs][0] = u; pairs[npairs][1] = v; npairs++;
                    }
                int A[6] = {0}, cur_deg[4] = {0};

                auto enum_adj = [&](auto &selfA, int pidx) -> void {
                    if (pidx == npairs) {
                        for (int v = 0; v < n; ++v)
                            if (cur_deg[v] != rdeg[v]) return;

                        int comp[4];
                        for (int v = 0; v < n; ++v) comp[v] = v;
                        auto froot = [&](int x) { while (comp[x] != x) x = comp[x]; return x; };
                        vector<pair<int, int>> edges;
                        for (int e = 0; e < npairs; ++e) {
                            for (int c = 0; c < A[e]; ++c) edges.push_back({pairs[e][0], pairs[e][1]});
                            if (A[e] > 0) {
                                int ru = froot(pairs[e][0]), rv = froot(pairs[e][1]);
                                if (ru != rv) comp[ru] = rv;
                            }
                        }
                        int comp_ports[4] = {0};
                        for (int v = 0; v < n; ++v) comp_ports[froot(v)] += d[v];
                        for (int v = 0; v < n; ++v) {
                            if (comp_ports[froot(v)] == 0) return;
                            if (comp_ports[froot(v)] == 1) return;
                        }

                        int slot_v[6], si = 0;
                        for (int v = 0; v < n; ++v)
                            for (int c = 0; c < d[v]; ++c) slot_v[si++] = v;

                        int m = (int)edges.size();
                        int used_mask[4] = {0}, slot_col[6] = {0};
                        vector<array<int, 6>> colorings;

                        auto bt_edges = [&](auto &selfE, int ei) -> void {
                            if (ei == m) {
                                auto bt_slots = [&](auto &selfS, int sj) -> void {
                                    if (sj == k) {
                                        array<int, 6> arr = {0, 0, 0, 0, 0, 0};
                                        for (int t = 0; t < k; ++t) arr[t] = slot_col[t];
                                        colorings.push_back(arr);
                                        return;
                                    }
                                    int v = slot_v[sj];
                                    for (int col = 0; col < 3; ++col) {
                                        if (!(used_mask[v] & (1 << col))) {
                                            used_mask[v] |= (1 << col);
                                            slot_col[sj] = col;
                                            selfS(selfS, sj + 1);
                                            used_mask[v] ^= (1 << col);
                                        }
                                    }
                                };
                                bt_slots(bt_slots, 0);
                                return;
                            }
                            int u = edges[ei].first, v = edges[ei].second;
                            for (int col = 0; col < 3; ++col) {
                                if (!(used_mask[u] & (1 << col)) && !(used_mask[v] & (1 << col))) {
                                    used_mask[u] |= (1 << col); used_mask[v] |= (1 << col);
                                    selfE(selfE, ei + 1);
                                    used_mask[u] ^= (1 << col); used_mask[v] ^= (1 << col);
                                }
                            }
                        };
                        bt_edges(bt_edges, 0);
                        if (colorings.empty()) return;

                        vector<int> vseq(slot_v, slot_v + k);
                        sort(vseq.begin(), vseq.end());
                        do {
                            int pos_to_slot[6], v_occ[4] = {0}, v_first_slot[4] = {0};
                            int cur = 0;
                            for (int v = 0; v < n; ++v) { v_first_slot[v] = cur; cur += d[v]; }
                            for (int t = 0; t < k; ++t) {
                                int v = vseq[t];
                                pos_to_slot[t] = v_first_slot[v] + v_occ[v]++;
                            }
                            for (int p_int = max(0, k - 3); p_int <= min(3, k); ++p_int) {
                                int q_int = k - p_int;
                                int max_w = min(3 - p_int, 3 - q_int);
                                for (int w = 0; w <= max_w; ++w) {
                                    int p = p_int + w, q = q_int + w;
                                    for (int lmask = 0; lmask < (1 << p); ++lmask) {
                                        if (__builtin_popcount(lmask) != w) continue;
                                        for (int rmask = 0; rmask < (1 << q); ++rmask) {
                                            if (__builtin_popcount(rmask) != w) continue;
                                            int lw[3], rw[3], li[3], ri[3];
                                            int lwc = 0, rwc = 0, lic = 0, ric = 0;
                                            for (int i = 0; i < p; ++i) {
                                                if (lmask & (1 << i)) lw[lwc++] = i; else li[lic++] = i;
                                            }
                                            for (int j = 0; j < q; ++j) {
                                                if (rmask & (1 << j)) rw[rwc++] = j; else ri[ric++] = j;
                                            }
                                            for (int iw = 0; iw < fact[w]; ++iw) {
                                                StripGraph ag;
                                                ag.n = n; ag.p = p; ag.q = q;
                                                ag.int_edges = edges;
                                                ag.left_attach.assign(p, -1);
                                                ag.right_attach.assign(q, -1);
                                                uint16_t wcode = 0;
                                                for (int i = 0; i < p; ++i) wcode |= (3u << (2 * i));
                                                int raw_part[6];
                                                for (int a = 0; a < p_int; ++a) {
                                                    int lp = li[a], v = vseq[a];
                                                    ag.left_attach[lp] = v;
                                                    raw_part[lp] = froot(v);
                                                }
                                                for (int b = 0; b < q_int; ++b) {
                                                    int rp = ri[b], v = vseq[p_int + b];
                                                    ag.right_attach[rp] = v;
                                                    raw_part[p + rp] = froot(v);
                                                }
                                                for (int a = 0; a < w; ++a) {
                                                    int lp = lw[a], rp = rw[perms[w][iw][a]];
                                                    ag.wires.push_back({lp, rp});
                                                    wcode &= ~(3u << (2 * lp));
                                                    wcode |= (uint16_t)(rp << (2 * lp));
                                                    raw_part[lp] = 4 + a;
                                                    raw_part[p + rp] = 4 + a;
                                                }
                                                int tot_k = p + q;
                                                const OrbitTable &ot = orbit_tables[tot_k];
                                                uint32_t rel_mask = 0;
                                                int nwc = pow3[w];
                                                for (const auto &col : colorings) {
                                                    int dig[6];
                                                    for (int a = 0; a < p_int; ++a) dig[li[a]] = col[pos_to_slot[a]];
                                                    for (int b = 0; b < q_int; ++b) dig[p + ri[b]] = col[pos_to_slot[p_int + b]];
                                                    for (int wc = 0; wc < nwc; ++wc) {
                                                        int tmp = wc;
                                                        for (int a = 0; a < w; ++a) {
                                                            int cval = tmp % 3; tmp /= 3;
                                                            dig[lw[a]] = cval;
                                                            dig[p + rw[perms[w][iw][a]]] = cval;
                                                        }
                                                        int tup = 0;
                                                        for (int t = 0; t < tot_k; ++t) tup = tup * 3 + dig[t];
                                                        rel_mask |= (1u << ot.tuple_to_orbit[tup]);
                                                    }
                                                }
                                                ag.state = {(uint8_t)p, (uint8_t)q, rel_mask, canonical_part(raw_part, tot_k), wcode};
                                                all_atoms.push_back(std::move(ag));
                                                count_by_n[n]++;
                                            }
                                        }
                                    }
                                }
                            }
                        } while (next_permutation(vseq.begin(), vseq.end()));
                        return;
                    }
                    int u = pairs[pidx][0], v = pairs[pidx][1];
                    int max_add = min(rdeg[u] - cur_deg[u], rdeg[v] - cur_deg[v]);
                    for (int add = 0; add <= max_add; ++add) {
                        A[pidx] = add; cur_deg[u] += add; cur_deg[v] += add;
                        selfA(selfA, pidx + 1);
                        cur_deg[u] -= add; cur_deg[v] -= add;
                    }
                };
                enum_adj(enum_adj, 0);
                return;
            }
            for (int dv = max_d; dv >= 0; --dv) {
                d[idx] = dv;
                self(self, idx + 1, dv, sum_d + dv);
            }
        };
        enum_d(enum_d, 0, 3, 0);
    }
}

bool has_any_wire(const State &s) {
    for (int i = 0; i < s.p; ++i)
        if (((s.wire_code >> (2 * i)) & 3) < 3) return true;
    return false;
}

int orbit_size_LR(const State &s) {
    set<State> orb;
    for (int il = 0; il < fact[s.p]; ++il)
        for (int ir = 0; ir < fact[s.q]; ++ir)
            orb.insert(permute_state(s, perms[s.p][il], perms[s.q][ir]));
    return (int)orb.size();
}

string part_str(const State &s) {
    string res;
    for (int i = 0; i < s.p + s.q; ++i) {
        res.push_back('0' + ((s.part_code >> (3 * i)) & 7));
    }
    return res;
}

string wire_str(const State &s) {
    string res;
    for (int i = 0; i < s.p; ++i) {
        int r = (s.wire_code >> (2 * i)) & 3;
        if (r < 3) {
            if (!res.empty()) res += ",";
            res += "L" + to_string(i) + "-R" + to_string(r);
        }
    }
    return res.empty() ? "-" : res;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    init_orbit_tables();

    vector<StripGraph> all_atoms;
    array<int, 5> count_by_n;
    generate_atoms(all_atoms, count_by_n);
    auto t1 = chrono::steady_clock::now();

    cout << "Atom instances by n: ";
    for (int n = 0; n <= 4; ++n) cout << "n=" << n << ":" << count_by_n[n] << " ";
    cout << "total=" << all_atoms.size() << "\n";

    // Unique exact atoms (min n)
    unordered_map<State, int, StateHash> exact_atom_idx;
    for (int i = 0; i < (int)all_atoms.size(); ++i) {
        const State &st = all_atoms[i].state;
        auto it = exact_atom_idx.find(st);
        if (it == exact_atom_idx.end() || all_atoms[i].n < all_atoms[it->second].n) {
            exact_atom_idx[st] = i;
        }
    }

    // Build right-S_q-canonical atom list (storing actual permuted StripGraph matching rc!)
    unordered_map<State, StripGraph, StateHash> rcanon_atoms_map;
    for (auto &[st, idx] : exact_atom_idx) {
        const StripGraph &ag = all_atoms[idx];
        CanonResult cr = canonicalize_R_with_perm(st);
        auto it = rcanon_atoms_map.find(cr.st);
        if (it == rcanon_atoms_map.end() || ag.n < it->second.n) {
            rcanon_atoms_map[cr.st] = permute_graph(ag, perms[ag.p][0], perms[ag.q][cr.ir]);
        }
    }

    // Sort rcanon atoms deterministically
    vector<StripGraph> rcanon_atoms;
    for (auto &[st, sg] : rcanon_atoms_map) rcanon_atoms.push_back(sg);
    sort(rcanon_atoms.begin(), rcanon_atoms.end(), [](const StripGraph &a, const StripGraph &b) {
        if (a.n != b.n) return a.n < b.n;
        return a.state < b.state;
    });

    struct RightAtom {
        int id;
        State st;
        BoolMat mat;
        int n;
    };
    vector<RightAtom> right_atoms_by_r[4];
    for (int i = 0; i < (int)rcanon_atoms.size(); ++i) {
        RightAtom ra{i, rcanon_atoms[i].state, state_to_mat(rcanon_atoms[i].state), rcanon_atoms[i].n};
        right_atoms_by_r[ra.st.p].push_back(ra);
    }

    // 1. Canonical Dijkstra with exact permutation tracking for witness reconstruction
    unordered_map<State, int, StateHash> state_to_id;
    vector<State> id_to_state;
    vector<int> dist;
    vector<int> prev_state;
    vector<int> prev_ra; // index in rcanon_atoms
    vector<int> prev_il, prev_ir; // perms to canonicalize (u o ra) or seed

    using PQItem = pair<int, int>;
    priority_queue<PQItem, vector<PQItem>, greater<PQItem>> pq;

    for (int i = 0; i < (int)rcanon_atoms.size(); ++i) {
        const StripGraph &ag = rcanon_atoms[i];
        CanonResult cr = canonicalize_LR_with_perm(ag.state);
        auto it = state_to_id.find(cr.st);
        if (it == state_to_id.end()) {
            int id = (int)id_to_state.size();
            state_to_id[cr.st] = id;
            id_to_state.push_back(cr.st);
            dist.push_back(ag.n);
            prev_state.push_back(-1);
            prev_ra.push_back(i);
            prev_il.push_back(cr.il);
            prev_ir.push_back(cr.ir);
            pq.push({ag.n, id});
        } else if (ag.n < dist[it->second]) {
            int id = it->second;
            dist[id] = ag.n;
            prev_state[id] = -1;
            prev_ra[id] = i;
            prev_il[id] = cr.il;
            prev_ir[id] = cr.ir;
            pq.push({ag.n, id});
        }
    }

    while (!pq.empty()) {
        auto [d, uid] = pq.top();
        pq.pop();
        if (d != dist[uid]) continue;
        State u = id_to_state[uid];
        BoolMat mU = state_to_mat(u);
        for (const auto &ra : right_atoms_by_r[u.q]) {
            State nxt;
            if (!compose_states(u, mU, ra.st, ra.mat, nxt)) continue;
            CanonResult cr = canonicalize_LR_with_perm(nxt);
            int nd = d + ra.n;
            auto it = state_to_id.find(cr.st);
            if (it == state_to_id.end()) {
                int vid = (int)id_to_state.size();
                state_to_id[cr.st] = vid;
                id_to_state.push_back(cr.st);
                dist.push_back(nd);
                prev_state.push_back(uid);
                prev_ra.push_back(ra.id);
                prev_il.push_back(cr.il);
                prev_ir.push_back(cr.ir);
                pq.push({nd, vid});
            } else if (nd < dist[it->second]) {
                int vid = it->second;
                dist[vid] = nd;
                prev_state[vid] = uid;
                prev_ra[vid] = ra.id;
                prev_il[vid] = cr.il;
                prev_ir[vid] = cr.ir;
                pq.push({nd, vid});
            }
        }
    }
    auto t2 = chrono::steady_clock::now();
    cout << "Canonical Dijkstra: " << id_to_state.size() << " states in "
         << chrono::duration<double>(t2 - t1).count() << "s\n";

    // 2. FULL CLOSURE & TRIANGLE INEQUALITY AUDIT on canonical table
    size_t valid_trans = 0, total_trans = 0;
    for (int uid = 0; uid < (int)id_to_state.size(); ++uid) {
        State u = id_to_state[uid];
        BoolMat mU = state_to_mat(u);
        for (const auto &ra : right_atoms_by_r[u.q]) {
            total_trans++;
            State nxt;
            if (!compose_states(u, mU, ra.st, ra.mat, nxt)) continue;
            valid_trans++;
            CanonResult cr = canonicalize_LR_with_perm(nxt);
            auto it = state_to_id.find(cr.st);
            if (it == state_to_id.end()) {
                cerr << "CLOSURE FAILURE!\n";
                return 1;
            }
            if (dist[it->second] > dist[uid] + ra.n) {
                cerr << "TRIANGLE INEQUALITY FAILURE!\n";
                return 1;
            }
        }
    }
    cout << "Canonical closure & triangle inequality VERIFIED: " << valid_trans
         << " valid / " << total_trans << " total transitions, 0 violations.\n";

    // 3. INDEPENDENT FULL UNREDUCED DIJKSTRA CROSS-CHECK (NO S_p x S_q reduction!)
    auto t3 = chrono::steady_clock::now();
    struct ExactAtom {
        State st;
        BoolMat mat;
        int n;
    };
    vector<ExactAtom> exact_atoms_by_r[4];
    for (auto &[st, idx] : exact_atom_idx) {
        exact_atoms_by_r[st.p].push_back({st, state_to_mat(st), all_atoms[idx].n});
    }
    unordered_map<State, int, StateHash> u_state_to_id;
    vector<State> u_id_to_state;
    vector<int> u_dist;
    priority_queue<PQItem, vector<PQItem>, greater<PQItem>> upq;
    for (auto &[st, idx] : exact_atom_idx) {
        int id = (int)u_id_to_state.size();
        u_state_to_id[st] = id;
        u_id_to_state.push_back(st);
        u_dist.push_back(all_atoms[idx].n);
        upq.push({all_atoms[idx].n, id});
    }
    while (!upq.empty()) {
        auto [d, uid] = upq.top();
        upq.pop();
        if (d != u_dist[uid]) continue;
        State u = u_id_to_state[uid];
        BoolMat mU = state_to_mat(u);
        for (const auto &ea : exact_atoms_by_r[u.q]) {
            State nxt;
            if (!compose_states(u, mU, ea.st, ea.mat, nxt)) continue;
            int nd = d + ea.n;
            auto it = u_state_to_id.find(nxt);
            if (it == u_state_to_id.end()) {
                int vid = (int)u_id_to_state.size();
                u_state_to_id[nxt] = vid;
                u_id_to_state.push_back(nxt);
                u_dist.push_back(nd);
                upq.push({nd, vid});
            } else if (nd < u_dist[it->second]) {
                u_dist[it->second] = nd;
                upq.push({nd, it->second});
            }
        }
    }
    auto t4 = chrono::steady_clock::now();
    cout << "Full UNREDUCED Dijkstra: " << u_id_to_state.size() << " states in "
         << chrono::duration<double>(t4 - t3).count() << "s\n";

    // Cross-check EVERY unreduced state against canonical table!
    int mismatch = 0;
    for (int i = 0; i < (int)u_id_to_state.size(); ++i) {
        CanonResult cr = canonicalize_LR_with_perm(u_id_to_state[i]);
        auto it = state_to_id.find(cr.st);
        if (it == state_to_id.end() || dist[it->second] != u_dist[i]) {
            mismatch++;
        }
    }
    cout << "Unreduced vs Canonical cross-check: " << mismatch << " mismatches out of "
         << u_id_to_state.size() << " states!\n";
    if (mismatch > 0) return 1;

    // 4. Reconstruct explicit StripGraph witnesses for ALL 3605 canonical states and verify acyclicity + vertex count
    vector<StripGraph> witnesses(id_to_state.size());
    vector<bool> built(id_to_state.size(), false);
    auto build_witness = [&](auto &self, int id, int depth) -> const StripGraph & {
        if (depth > 50) { cerr << "CYCLE IN PREDECESSORS!\n"; exit(1); }
        if (built[id]) return witnesses[id];
        if (prev_state[id] == -1) {
            const StripGraph &ag = rcanon_atoms[prev_ra[id]];
            witnesses[id] = permute_graph(ag, perms[ag.p][prev_il[id]], perms[ag.q][prev_ir[id]]);
        } else {
            const StripGraph &ug = self(self, prev_state[id], depth + 1);
            const StripGraph &ag = rcanon_atoms[prev_ra[id]];
            StripGraph g = glue_graphs(ug, ag);
            witnesses[id] = permute_graph(g, perms[g.p][prev_il[id]], perms[g.q][prev_ir[id]]);
        }
        if (witnesses[id].n != dist[id]) {
            cerr << "WITNESS VERTEX COUNT MISMATCH for state " << id << "\n";
            exit(1);
        }
        built[id] = true;
        return witnesses[id];
    };
    for (int id = 0; id < (int)id_to_state.size(); ++id) {
        build_witness(build_witness, id, 0);
    }
    cout << "All " << id_to_state.size() << " canonical witnesses reconstructed (acyclic, exact vertex count)!\n";

    // 5. Write certificate files to artifacts/file_generation/ttl=63d/intermediate/cert/
    string outdir = "artifacts/file_generation/ttl=63d/intermediate/cert";
    // Write rcanon_atoms.tsv
    {
        ofstream f(outdir + "/rcanon_atoms.tsv");
        f << "ra_id\tn\tp\tq\trel_mask_hex\tpart\twires\tint_edges\tleft_attach\tright_attach\n";
        for (int i = 0; i < (int)rcanon_atoms.size(); ++i) {
            const auto &ag = rcanon_atoms[i];
            f << i << "\t" << ag.n << "\t" << ag.p << "\t" << ag.q << "\t"
              << hex << ag.state.rel_mask << dec << "\t"
              << part_str(ag.state) << "\t" << wire_str(ag.state) << "\t";
            for (size_t e = 0; e < ag.int_edges.size(); ++e) {
                if (e) f << ";";
                f << ag.int_edges[e].first << "-" << ag.int_edges[e].second;
            }
            if (ag.int_edges.empty()) f << "-";
            f << "\t";
            for (int l = 0; l < ag.p; ++l) { if (l) f << ","; f << ag.left_attach[l]; }
            if (ag.p == 0) f << "-";
            f << "\t";
            for (int r = 0; r < ag.q; ++r) { if (r) f << ","; f << ag.right_attach[r]; }
            if (ag.q == 0) f << "-";
            f << "\n";
        }
    }
    // Write states.tsv
    {
        ofstream f(outdir + "/states.tsv");
        f << "state_id\tp\tq\trel_mask_hex\tpart\twires\tdist\tprev_state\tprev_ra\tprev_il\tprev_ir\torbit_size\tis_final\n";
        for (int id = 0; id < (int)id_to_state.size(); ++id) {
            const State &s = id_to_state[id];
            bool fin = (!has_any_wire(s) && dist[id] >= 1);
            f << id << "\t" << (int)s.p << "\t" << (int)s.q << "\t"
              << hex << s.rel_mask << dec << "\t"
              << part_str(s) << "\t" << wire_str(s) << "\t"
              << dist[id] << "\t" << prev_state[id] << "\t" << prev_ra[id] << "\t"
              << prev_il[id] << "\t" << prev_ir[id] << "\t"
              << orbit_size_LR(s) << "\t" << (fin ? 1 : 0) << "\n";
        }
    }
    // Write key witnesses (all K=22 states, plus max witness for every (p,q) group) in JSON-like TSV
    {
        ofstream f(outdir + "/key_witnesses.tsv");
        f << "tag\tstate_id\tp\tq\tdist\trel_mask_hex\tpart\twires\torbit_size\tint_edges\tleft_attach\tright_attach\tchain\n";
        // Find max dist per (p,q) for final states
        map<pair<int,int>, int> pq_max;
        for (int id = 0; id < (int)id_to_state.size(); ++id) {
            const State &s = id_to_state[id];
            if (!has_any_wire(s) && dist[id] >= 1) {
                pq_max[{s.p, s.q}] = max(pq_max[{s.p, s.q}], dist[id]);
            }
        }
        set<pair<int,int>> emitted_pq;
        for (int id = 0; id < (int)id_to_state.size(); ++id) {
            const State &s = id_to_state[id];
            if (has_any_wire(s) || dist[id] < 1) continue;
            bool is_max22 = (dist[id] == 22);
            bool is_pq_max = (dist[id] == pq_max[{s.p, s.q}] && !emitted_pq.count({s.p, s.q}));
            if (!is_max22 && !is_pq_max) continue;
            if (is_pq_max) emitted_pq.insert({s.p, s.q});
            string tag = is_max22 ? "MAX_K22" : ("PQ_MAX_" + to_string(s.p) + "_" + to_string(s.q));
            const auto &wg = witnesses[id];
            // Reconstruct chain
            vector<string> steps;
            int cur = id;
            while (cur != -1) {
                steps.push_back("ra" + to_string(prev_ra[cur]) + "(n=" + to_string(rcanon_atoms[prev_ra[cur]].n) +
                                ",pL=" + to_string(prev_il[cur]) + ",pR=" + to_string(prev_ir[cur]) + ")");
                cur = prev_state[cur];
            }
            reverse(steps.begin(), steps.end());
            string chain;
            for (size_t k = 0; k < steps.size(); ++k) { if (k) chain += " -> "; chain += steps[k]; }

            f << tag << "\t" << id << "\t" << (int)s.p << "\t" << (int)s.q << "\t" << dist[id] << "\t"
              << hex << s.rel_mask << dec << "\t" << part_str(s) << "\t" << wire_str(s) << "\t"
              << orbit_size_LR(s) << "\t";
            for (size_t e = 0; e < wg.int_edges.size(); ++e) {
                if (e) f << ";";
                f << wg.int_edges[e].first << "-" << wg.int_edges[e].second;
            }
            if (wg.int_edges.empty()) f << "-";
            f << "\t";
            for (int l = 0; l < wg.p; ++l) { if (l) f << ","; f << wg.left_attach[l]; }
            if (wg.p == 0) f << "-";
            f << "\t";
            for (int r = 0; r < wg.q; ++r) { if (r) f << ","; f << wg.right_attach[r]; }
            if (wg.q == 0) f << "-";
            f << "\t" << chain << "\n";
        }
    }

    struct rusage ru;
    getrusage(RUSAGE_SELF, &ru);
    cout << "Peak RSS memory: " << (ru.ru_maxrss / 1024.0) << " MB\n";
    return 0;
}
