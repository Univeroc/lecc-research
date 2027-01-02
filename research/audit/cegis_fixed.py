#!/usr/bin/env python3
"""
Exact SAT/CEGIS Counterexample Search for the Ordinary Static 3-List Edge Coloring Conjecture
on Non-Planar Class-1 Cubic Simple Graphs (prioritizing n >= 10).

Reference: PALOMAR-2026-12-06-000053 (offline 3-edge-choosability of G8 via Dvorak arXiv:2301.06571)
and Zdenek Dvorak, "An efficient implementation and a strengthening of Alon-Tarsi list coloring method"
(arXiv:2301.06571, Theorem 5).

Proven necessary conditions enforced (NO unproven saturation conditions are used):
1. Class-1 simple cubic graph G (verified with explicit 3-edge-coloring witness), non-planar
   (verified via K_{3,3} subdivision), non-bipartite (bipartite graphs satisfy LECC by Galvin 1995),
   and Alon-Tarsi coefficient [x^(2,...,2)] P_{L(G)} == 0 (else 3-edge-choosable by Alon-Tarsi).
2. Minimal palette condition: palette size k >= 4 (since chi'(G) = 3), every color appears in at least
   one edge list, with lossless color-label symmetry breaking.
3. Pairwise intersecting color supports: for every pair of distinct colors c1 < c2, there exists an
   edge e with {c1, c2} subseteq L(e).
   Proof: if supp(c1) cap supp(c2) = empty, merging c1 and c2 preserves |L(e)| = 3 and cannot create
   new proper colorings, contradicting minimality of palette size k.
   Corollary: C(k, 2) <= 3m, bounding k <= floor((1 + sqrt(1 + 24m)) / 2).
4. Dvorak Theorem 5 linear constraints: for every color c in the palette, A * chi_c = 0 over Z, where
   A[e0, z] = [x^(f^(e0) + 1_z)] P_{L(G)} with f^(e0)(e0) = 1 and f^(e0)(e) = 2 for e != e0.

For any non-colorable candidate found, this script automatically emits:
- Complete graph edge list and ordinary 3-edge-coloring witness
- Complete 3-list assignment L
- Independent exact bitmask backtracking UNSAT verification
- Independent DIMACS CNF file for external CDCL + DRAT/LRAT verification (e.g., CaDiCaL + drat-trim)
- Standalone Lean 4 formalization certificate snippet
"""

import argparse
import itertools
import json
import math
import time
from collections import defaultdict
from sympy import Matrix
from ortools.sat.python import cp_model


# =============================================================================
# 1. Graph Utilities: Generation, Planarity (K_{3,3} subdivision), Class-1
# =============================================================================

def edges_to_adj(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return adj


def is_connected(n, adj):
    vis = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in vis:
                vis.add(v)
                stack.append(v)
    return len(vis) == n


def canonical_form(n, adj):
    adj_sets = [set(adj[i]) for i in range(n)]
    sigs = []
    for u in range(n):
        c3 = 0
        c4 = 0
        nbrs = adj[u]
        for i in range(3):
            for j in range(i + 1, 3):
                if nbrs[j] in adj_sets[nbrs[i]]:
                    c3 += 1
        for i in range(3):
            for j in range(i + 1, 3):
                c4 += len(adj_sets[nbrs[i]] & adj_sets[nbrs[j]]) - 1
        sigs.append((c3, c4))
    groups = defaultdict(list)
    for u, s in enumerate(sigs):
        groups[s].append(u)
    group_list = [groups[s] for s in sorted(groups.keys())]
    pos_to_group = [gi for gi, g in enumerate(group_list) for _ in g]
    best = [None]
    perm = [-1] * n
    used = [False] * n

    def dfs(pos, cur_bits):
        if best[0] is not None and cur_bits > best[0][:len(cur_bits)]:
            return
        if pos == n:
            if best[0] is None or cur_bits < best[0]:
                best[0] = cur_bits
            return
        gi = pos_to_group[pos]
        for v in group_list[gi]:
            if not used[v]:
                used[v] = True
                perm[pos] = v
                av = adj_sets[v]
                nb = cur_bits + tuple(1 if perm[p] in av else 0 for p in range(pos))
                if best[0] is None or nb <= best[0][:len(nb)]:
                    dfs(pos + 1, nb)
                used[v] = False
                perm[pos] = -1

    dfs(0, ())
    return best[0]


def generate_cubic_graphs(n):
    """Exact enumeration of all connected simple cubic graphs on n vertices (n even)."""
    adj = [[] for _ in range(n)]
    deg = [0] * n

    def add_edge(u, v):
        adj[u].append(v); adj[v].append(u); deg[u] += 1; deg[v] += 1

    def rem_edge(u, v):
        adj[u].pop(); adj[v].pop(); deg[u] -= 1; deg[v] -= 1

    add_edge(0, 1); add_edge(0, 2); add_edge(0, 3)
    seen = set()
    graphs = []

    def backtrack(u, start_v):
        while u < n and deg[u] == 3:
            u += 1
            start_v = u + 1
        if u == n:
            if is_connected(n, adj):
                cf = canonical_form(n, adj)
                if cf not in seen:
                    seen.add(cf)
                    edges = [(i, j) for i in range(n) for j in adj[i] if i < j]
                    graphs.append((n, edges))
            return
        need = 3 - deg[u]
        avail = [v for v in range(start_v, n) if deg[v] < 3 and v not in adj[u]]
        if len(avail) < need:
            return
        used_zero = False
        for v in avail:
            if deg[v] == 0:
                if used_zero:
                    continue
                used_zero = True
            add_edge(u, v)
            backtrack(u, v + 1)
            rem_edge(u, v)

    backtrack(1, 2)
    return graphs


def expand_cubic_graphs(prev_graphs):
    """Generate (n+2)-vertex simple cubic graphs via edge-subdivision+join and vertex-truncation."""
    seen = set()
    out = []
    for n, edges in prev_graphs:
        m = len(edges)
        new_n = n + 2
        for i in range(m):
            u1, v1 = edges[i]
            for j in range(i + 1, m):
                u2, v2 = edges[j]
                new_edges = [e for idx, e in enumerate(edges) if idx != i and idx != j]
                a, b = n, n + 1
                new_edges.extend([(u1, a), (v1, a), (u2, b), (v2, b), (a, b)])
                cf = canonical_form(new_n, edges_to_adj(new_n, new_edges))
                if cf not in seen:
                    seen.add(cf)
                    out.append((new_n, sorted((min(x, y), max(x, y)) for x, y in new_edges)))
        adj_old = edges_to_adj(n, edges)
        for v in range(n):
            n0, n1, n2 = adj_old[v]
            new_edges = [e for e in edges if v not in e]
            a, b = n, n + 1
            new_edges.extend([(v, n0), (a, n1), (b, n2), (v, a), (v, b), (a, b)])
            cf = canonical_form(new_n, edges_to_adj(new_n, new_edges))
            if cf not in seen:
                seen.add(cf)
                out.append((new_n, sorted((min(x, y), max(x, y)) for x, y in new_edges)))
    return out


def find_k33_subdivision(n, edges):
    """
    For a cubic graph, G is non-planar iff G contains a K_{3,3} subdivision.
    Returns (A, B, paths) witness if non-planar, else None.
    """
    adj = edges_to_adj(n, edges)
    verts = list(range(n))
    for six in itertools.combinations(verts, 6):
        six_set = set(six)
        a0, rest = six[0], six[1:]
        for a_rest in itertools.combinations(rest, 2):
            A = (a0,) + a_rest
            B = tuple(v for v in rest if v not in a_rest)
            if any(y in A for x in A for y in adj[x]):
                continue
            if any(y in B for x in B for y in adj[x]):
                continue
            needed = []
            paths = {}
            ok = True
            for a in A:
                direct_b = [y for y in adj[a] if y in B]
                out_nbrs = [y for y in adj[a] if y not in six_set]
                miss_b = [b for b in B if b not in direct_b]
                if len(out_nbrs) != len(miss_b):
                    ok = False
                    break
                for b in direct_b:
                    paths[(a, b)] = [a, b]
                for b in miss_b:
                    needed.append((a, b))
            if not ok:
                continue
            if not needed:
                return (A, B, paths)

            used_out = set()

            def route(idx):
                if idx == len(needed):
                    return True
                a, b = needed[idx]

                def dfs_path(curr, cur_path):
                    for nxt in adj[curr]:
                        if nxt == b:
                            paths[(a, b)] = cur_path + [b]
                            if route(idx + 1):
                                return True
                            del paths[(a, b)]
                        elif nxt not in six_set and nxt not in used_out:
                            used_out.add(nxt)
                            if dfs_path(nxt, cur_path + [nxt]):
                                return True
                            used_out.remove(nxt)
                    return False

                for nxt in adj[a]:
                    if nxt not in six_set and nxt not in used_out:
                        used_out.add(nxt)
                        if dfs_path(nxt, [a, nxt]):
                            return True
                        used_out.remove(nxt)
                return False

            if route(0):
                return (A, B, paths)
    return None


def is_bipartite(n, edges):
    adj = edges_to_adj(n, edges)
    col = [-1] * n
    for s in range(n):
        if col[s] == -1:
            col[s] = 0
            q = [s]
            while q:
                u = q.pop()
                for v in adj[u]:
                    if col[v] == -1:
                        col[v] = 1 - col[u]
                        q.append(v)
                    elif col[v] == col[u]:
                        return False
    return True


def find_3_edge_coloring(n, edges):
    """Returns a proper 3-edge-coloring witness (list of length m in {0,1,2}) if Class-1, else None."""
    m = len(edges)
    model = cp_model.CpModel()
    c = [model.NewIntVar(0, 2, f'c_{i}') for i in range(m)]
    inc = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        inc[u].append(i); inc[v].append(i)
    for v in range(n):
        model.AddAllDifferent([c[i] for i in inc[v]])
    solver = cp_model.CpSolver()
    if solver.Solve(model) in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return [solver.Value(c[i]) for i in range(m)]
    return None


# =============================================================================
# 2. Exact Alon-Tarsi & Dvorak Theorem 5 Matrix via Frontier DP
# =============================================================================

def compute_at_and_dvorak(n, edges):
    """
    Computes exact integer:
    - AT_coeff = [x^(2,...,2)] P_{L(G)}
    - Dvorak matrix A (m x m): A[e0][z] = [x^(f^(e0) + 1_z)] P_{L(G)}
    """
    m = len(edges)
    inc = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        inc[u].append(i); inc[v].append(i)

    # Greedy minimum-frontier vertex ordering (VSEP)
    rem = set(range(n))
    order = []
    active_edges = set()
    while rem:
        best_v = min(
            rem,
            key=lambda v: (len((active_edges - set(inc[v])) | (set(inc[v]) - active_edges)),
                           -len(set(inc[v]) & active_edges))
        )
        order.append(best_v)
        rem.remove(best_v)
        inc_v = set(inc[best_v])
        active_edges = (active_edges - inc_v) | (inc_v - active_edges)

    dp = {((), -1, -1): 1}
    active_list = []
    tri_terms = [
        (2, 1, 0, -1), (1, 2, 0, +1),
        (0, 2, 1, -1), (0, 1, 2, +1),
        (1, 0, 2, -1), (2, 0, 1, +1),
    ]

    for v in order:
        v_edges = inc[v]
        pos_in_active = {e: idx for idx, e in enumerate(active_list)}
        finishing = [e for e in v_edges if e in pos_in_active]
        starting = [e for e in v_edges if e not in pos_in_active]
        new_active = [e for e in active_list if e not in finishing] + starting
        keep_indices = [pos_in_active[e] for e in active_list if e not in finishing]
        new_dp = defaultdict(int)

        for (degs, fe0, fz), coeff in dp.items():
            if coeff == 0:
                continue
            base_keep = tuple(degs[idx] for idx in keep_indices)
            cur_v = [degs[pos_in_active[e]] if e in pos_in_active else 0 for e in v_edges]
            for da, db, dc, sgn in tri_terms:
                d_new = (cur_v[0] + da, cur_v[1] + db, cur_v[2] + dc)
                n_fe0, n_fz = fe0, fz
                ok = True
                start_degs = []
                for k_idx in range(3):
                    ek, dk = v_edges[k_idx], d_new[k_idx]
                    if ek in pos_in_active:
                        if dk == 2:
                            pass
                        elif dk == 1:
                            if n_fe0 != -1:
                                ok = False; break
                            n_fe0 = ek
                        elif dk == 3:
                            if n_fz != -1:
                                ok = False; break
                            n_fz = ek
                        else:
                            ok = False; break
                    else:
                        start_degs.append(dk)
                if ok:
                    new_dp[(base_keep + tuple(start_degs), n_fe0, n_fz)] += coeff * sgn

        dp = new_dp
        active_list = new_active

    at_coeff = dp.get(((), -1, -1), 0)
    A = [[0] * m for _ in range(m)]
    for (degs, fe0, fz), coeff in dp.items():
        if coeff != 0 and fe0 != -1 and fz != -1:
            A[fe0][fz] = coeff
    for i in range(m):
        A[i][i] = at_coeff
    return at_coeff, A


def get_rref_int_rows(A):
    """Exact integer-scaled RREF rows of A over Q."""
    M = Matrix(A)
    rref, pivots = M.rref()
    rows = []
    for r in range(len(pivots)):
        row_q = [rref[r, j] for j in range(M.cols)]
        den = 1
        for q in row_q:
            den = math.lcm(den, int(q.q))
        rows.append([int(q * den) for q in row_q])
    return len(pivots), rows


# =============================================================================
# 3. Independent Oracles, DIMACS CNF Export, and Lean 4 Certificate Generator
# =============================================================================

def independent_backtrack_list_coloring(n, edges, lists, max_solutions=1):
    """
    Independent exact bitmask MRV backtracking verifier for L-edge-coloring.
    Returns up to `max_solutions` proper L-edge-colorings; empty list <=> provably UNSAT.
    """
    m = len(edges)
    edge_nbrs = [[] for _ in range(m)]
    inc = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        inc[u].append(i); inc[v].append(i)
    for v in range(n):
        a, b, c = inc[v]
        edge_nbrs[a].extend([b, c])
        edge_nbrs[b].extend([a, c])
        edge_nbrs[c].extend([a, b])

    avail = [sum(1 << c for c in lists[e]) for e in range(m)]
    assigned = [-1] * m
    sols = []

    def dfs(rem):
        if rem == 0:
            sols.append(tuple(assigned))
            return len(sols) >= max_solutions
        best_e, best_cnt = -1, 100
        for e in range(m):
            if assigned[e] == -1:
                cnt = avail[e].bit_count()
                if cnt == 0:
                    return False
                if cnt < best_cnt:
                    best_cnt, best_e = cnt, e
                    if cnt == 1:
                        break
        msk = avail[best_e]
        while msk:
            bit = msk & -msk
            msk ^= bit
            assigned[best_e] = bit.bit_length() - 1
            changed = []
            ok = True
            for nb in edge_nbrs[best_e]:
                if assigned[nb] == -1 and (avail[nb] & bit):
                    avail[nb] ^= bit
                    changed.append(nb)
                    if avail[nb] == 0:
                        ok = False
                        break
            if ok and dfs(rem - 1):
                for nb in changed:
                    avail[nb] |= bit
                assigned[best_e] = -1
                return True
            for nb in changed:
                avail[nb] |= bit
            assigned[best_e] = -1
        return False

    dfs(m)
    return sols


def export_list_coloring_dimacs(n, edges, lists, out_path):
    """
    Export exact L-edge-coloring instance to DIMACS CNF for independent external
    CDCL + DRAT/LRAT UNSAT verification (e.g., `cadical instance.cnf proof.drat && drat-trim instance.cnf proof.drat`).
    """
    m = len(edges)
    inc = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        inc[u].append(i); inc[v].append(i)

    var_id = {}
    nxt = 1
    for e in range(m):
        for c in lists[e]:
            var_id[(e, c)] = nxt
            nxt += 1
    clauses = []
    # Each edge gets at least one color from its list
    for e in range(m):
        clauses.append([var_id[(e, c)] for c in lists[e]])
        # At most one color per edge (pairwise)
        le = list(lists[e])
        for i in range(len(le)):
            for j in range(i + 1, len(le)):
                clauses.append([-var_id[(e, le[i])], -var_id[(e, le[j])]])
    # Adjacent edges cannot share the same color
    for v in range(n):
        ev = inc[v]
        for i in range(len(ev)):
            for j in range(i + 1, len(ev)):
                e1, e2 = ev[i], ev[j]
                common = set(lists[e1]) & set(lists[e2])
                for c in sorted(common):
                    clauses.append([-var_id[(e1, c)], -var_id[(e2, c)]])

    with open(out_path, "w") as f:
        f.write(f"c Ordinary static 3-list edge coloring UNSAT verification CNF (n={n}, m={m})\n")
        f.write(f"p cnf {nxt - 1} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")
    return nxt - 1, len(clauses)


def format_lean4_candidate(name, n, edges, col3, lists):
    """Generate a standalone Lean 4 certificate block for any discovered non-colorable candidate."""
    edge_strs = ", ".join(f"({u}, {v})" for u, v in edges)
    col_strs = ", ".join(str(c) for c in col3)
    list_strs = ", ".join("[" + ", ".join(str(c) for c in le) + "]" for le in lists)
    name = "Generated_" + name
    return f"""namespace ListEdgeColoringCEGIS
-- Auto-generated Lean 4 Counterexample Certificate for {name}
def {name}_edges : List (Nat × Nat) := [{edge_strs}]
def {name}_col3  : List Nat := [{col_strs}]
def {name}_lists : List (List Nat) := [{list_strs}]

def {name}_graph : CubicGraphSpec := ⟨{n}, {name}_edges⟩
theorem {name}_is_counterexample :
    isSimpleCubic {name}_graph = true ∧
    isProper3EdgeColoring {name}_graph {name}_col3 = true ∧
    isValid3ListAssignment {name}_graph {name}_lists = true ∧
    hasProperListEdgeColoring {name}_graph {name}_lists = false := by
  decide
end ListEdgeColoringCEGIS
"""


# =============================================================================
# 4. Exact SAT/CEGIS Counterexample Search Engine
# =============================================================================

def exact_sat_cegis_search(n, edges, A, max_k=None, time_limit_per_k=10.0, verbose=True):
    """
    Exact SAT/CEGIS search using ONLY proven necessary conditions:
      - |L(e)| = 3 for all e
      - Minimal palette size k >= 4 (Class-1), every color non-empty
      - Pairwise intersecting supports (proven exact for minimal palette => C(k,2) <= 3m)
      - Dvorak Theorem 5 exact RREF integer constraints: A_rref * chi_c = 0
      - Lossless symmetry breaking: |S(0)| >= |S(1)| >= ... >= |S(k-1)|
      - Exact CEGIS blocking clauses (with sound color-permutation blocking)
    NO unproven saturation conditions are used.
    """
    m = len(edges)
    k_upper = 4
    while (k_upper + 1) * k_upper // 2 <= 3 * m:
        k_upper += 1
    if max_k is not None:
        k_upper = min(k_upper, max_k)

    rank, rref_rows = get_rref_int_rows(A)
    results = {}
    total_iters = 0

    for k in range(4, k_upper + 1):
        t0 = time.time()
        model = cp_model.CpModel()
        chi = [[model.NewBoolVar(f'x_{c}_{e}') for e in range(m)] for c in range(k)]

        for e in range(m):
            model.Add(sum(chi[c][e] for c in range(k)) == 3)

        sz = [model.NewIntVar(1, m, f's_{c}') for c in range(k)]
        for c in range(k):
            model.Add(sz[c] == sum(chi[c][e] for e in range(m)))
        for c in range(k - 1):
            model.Add(sz[c] >= sz[c + 1])

        for c1 in range(k):
            for c2 in range(c1 + 1, k):
                both = []
                for e in range(m):
                    b = model.NewBoolVar(f'i_{c1}_{c2}_{e}')
                    model.AddImplication(b, chi[c1][e])
                    model.AddImplication(b, chi[c2][e])
                    both.append(b)
                model.AddBoolOr(both)

        for c in range(k):
            for row in rref_rows:
                model.Add(sum(val * chi[c][e] for e, val in enumerate(row) if val != 0) == 0)

        iters = 0
        status_str = "UNKNOWN"
        solver = cp_model.CpSolver()
        solver.parameters.num_search_workers = 1

        while True:
            elapsed = time.time() - t0
            if elapsed > time_limit_per_k:
                status_str = f"TIMEOUT({iters} iters, {elapsed:.1f}s)"
                break
            solver.parameters.max_time_in_seconds = max(0.2, time_limit_per_k - elapsed)
            st = solver.Solve(model)
            if st == cp_model.INFEASIBLE:
                status_str = f"PROVED_NONE({iters} iters, {time.time() - t0:.2f}s)"
                break
            elif st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                status_str = f"TIMEOUT_S({iters} iters, {time.time() - t0:.1f}s)"
                break

            iters += 1
            total_iters += 1
            lists = [tuple(c for c in range(k) if solver.Value(chi[c][e]) == 1) for e in range(m)]

            sols = independent_backtrack_list_coloring(n, edges, lists, max_solutions=3)
            if not sols:
                results[k] = f"COUNTEREXAMPLE({iters} iters, {time.time() - t0:.2f}s)"
                return (k, lists), results, total_iters

            for phi in sols:
                model.AddBoolOr([chi[phi[e]][e].Not() for e in range(m)])
                used_cols = sorted(set(phi))
                r = len(used_cols)
                if r <= 4:
                    col_to_idx = {c: idx for idx, c in enumerate(used_cols)}
                    cnt_p = 0
                    for perm in itertools.permutations(range(k), r):
                        if perm == tuple(used_cols):
                            continue
                        model.AddBoolOr([chi[perm[col_to_idx[phi[e]]]][e].Not() for e in range(m)])
                        cnt_p += 1
                        if cnt_p >= 24:
                            break

        results[k] = status_str
        if verbose:
            print(f"    k={k}: {status_str}", flush=True)

    return None, results, total_iters


def main():
    parser = argparse.ArgumentParser(description="Exact SAT/CEGIS 3-List Edge Coloring Search")
    parser.add_argument("--n", type=int, default=10, choices=[8, 10], help="Vertex order (8 or 10)")
    parser.add_argument("--time-per-k", type=float, default=5.0, help="Seconds per palette size k")
    parser.add_argument("--max-k", type=int, default=None, help="Optional cap on palette size k")
    args = parser.parse_args()

    gs = generate_cubic_graphs(args.n)
    print(f"Enumerated {len(gs)} connected simple cubic graphs on n={args.n} vertices.")
    for idx, (nv, edges) in enumerate(gs):
        k33 = find_k33_subdivision(nv, edges)
        if k33 is None:
            continue
        col3 = find_3_edge_coloring(nv, edges)
        if col3 is None:
            print(f"  G{nv}_{idx}: non-planar Class-2 (skipped)")
            continue
        if is_bipartite(nv, edges):
            print(f"  G{nv}_{idx}: non-planar Class-1 bipartite (3-edge-choosable by Galvin)")
            continue
        at_c, A = compute_at_and_dvorak(nv, edges)
        if at_c != 0:
            print(f"  G{nv}_{idx}: non-planar Class-1 AT={at_c} != 0 (3-edge-choosable by Alon-Tarsi)")
            continue
        rank, _ = get_rref_int_rows(A)
        print(f"\nCandidate G{nv}_{idx}: n={nv}, m={len(edges)}, AT=0, Dvorak_rank={rank}/{len(edges)}")
        print(f"  edges = {edges}")
        print(f"  3-edge-coloring witness = {col3}")
        ce, res, tot = exact_sat_cegis_search(nv, edges, A, max_k=args.max_k, time_limit_per_k=args.time_per_k)
        if ce is not None:
            k_val, lists = ce
            cnf_path = f"counterexample_G{nv}_{idx}_k{k_val}.cnf"
            nvars, nclauses = export_list_coloring_dimacs(nv, edges, lists, cnf_path)
            print(f"  !!! COUNTEREXAMPLE FOUND: k={k_val}, lists={lists}")
            print(f"  Exported DIMACS CNF ({nvars} vars, {nclauses} clauses) to {cnf_path}")
            print(format_lean4_candidate(f"G{nv}_{idx}", nv, edges, col3, lists))


if __name__ == "__main__":
    main()