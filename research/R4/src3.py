#!/usr/bin/env python3
"""
Self-contained verification script for LCC B5-P (Two-Color Compatibility).
Dependencies: Python 3.11+ (standard library only).
"""
import itertools
import sys
import time
from collections import defaultdict

G14_43_EDGES = [
    (0,4),(0,6),(0,8),(1,5),(1,6),(1,12),(2,7),(2,8),(2,10),
    (3,7),(3,10),(3,12),(4,5),(4,13),(5,9),(6,7),(8,9),(9,11),
    (10,11),(11,13),(12,13)
]

G8_EDGES = [
    (0,3),(0,4),(0,5),(1,3),(1,4),(1,6),(2,3),(2,4),(2,7),(5,6),(6,7),(5,7)
]

K33_EDGES = [
    (0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5)
]

BOUNDARY_MULTI = {
    "K2_triple": [(0,1),(0,1),(0,1)],
    "K4": [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)],
    "C4_double": [(0,1),(0,1),(1,2),(2,3),(2,3),(3,0)],
}

def get_inc(edges):
    inc = defaultdict(list)
    for idx, (u, v) in enumerate(edges):
        inc[u].append(idx)
        inc[v].append(idx)
    return inc

def compute_PF_poly(edges, inc, F_mask, max_deg):
    """Exact truncated polynomial P_F mod <x_e^{max_deg[e]+1}> using VSEP-style ordering."""
    m = len(edges)
    verts = sorted(inc.keys())
    v_factors = []
    for v in verts:
        fe = [e for e in inc[v] if (F_mask >> e) & 1]
        if len(fe) == 2:
            a, b = fe
            v_factors.append((fe, [((a,), 1), ((b,), -1)]))
        elif len(fe) == 3:
            a, b, c = fe
            terms = [
                ((a,a,b), 1), ((a,b,b), -1),
                ((b,b,c), 1), ((b,c,c), -1),
                ((c,c,a), 1), ((c,a,a), -1),
            ]
            v_factors.append((fe, terms))
    tot_deg = sum(len(terms[0][0]) for _, terms in v_factors)
    max_tot = sum(max_deg[e] for e in range(m) if (F_mask >> e) & 1)
    if tot_deg > max_tot:
        return {}
    for e in range(m):
        if (F_mask >> e) & 1 and max_deg[e] < 0:
            return {}

    rem = list(range(len(v_factors)))
    order = []
    seen = set()
    ec = defaultdict(int)
    for fe, _ in v_factors:
        for e in fe: ec[e] += 1
    while rem:
        best = min(rem, key=lambda idx: (
            sum(1 for e in v_factors[idx][0] if e not in seen)
            - sum(1 for e in v_factors[idx][0] if ec[e] == 1),
            sum(1 for e in v_factors[idx][0] if e not in seen)
        ))
        order.append(best); rem.remove(best)
        for e in v_factors[best][0]: seen.add(e); ec[e] -= 1

    poly = {0: 1}
    for idx in order:
        _, terms = v_factors[idx]
        new_poly = defaultdict(int)
        for mon, c in poly.items():
            for t_edges, tc in terms:
                nm = mon
                ok = True
                for e in t_edges:
                    cur = (nm >> (2*e)) & 3
                    if cur + 1 > max_deg[e]:
                        ok = False; break
                    nm += (1 << (2*e))
                if ok:
                    new_poly[nm] += c * tc
        poly = {k: v for k, v in new_poly.items() if v != 0}
        if not poly:
            return {}
    return poly

def all_matchings(edges, elist):
    res, used, cur = [], set(), []
    def bt(i):
        if i == len(elist):
            res.append(tuple(cur)); return
        e = elist[i]
        u, v = edges[e]
        if u not in used and v not in used:
            used.add(u); used.add(v); cur.append(e)
            bt(i+1)
            cur.pop(); used.remove(u); used.remove(v)
        bt(i+1)
    bt(0)
    return res

def check_R_ST(edges, inc, S_mask, T_mask):
    """Returns (is_zero, first_witness) where witness = (MS, MT, slack, num_monomials)."""
    m = len(edges)
    t = [((S_mask >> e) & 1) + ((T_mask >> e) & 1) for e in range(m)]
    S_edges = [e for e in range(m) if (S_mask >> e) & 1]
    T_edges = [e for e in range(m) if (T_mask >> e) & 1]
    sum_ST = len(S_edges) + len(T_edges)
    MS_list = sorted(all_matchings(edges, S_edges), key=lambda x: -len(x))
    MT_list = sorted(all_matchings(edges, T_edges), key=lambda x: -len(x))
    for MS in MS_list:
        MS_set = set(MS)
        MS_verts = {v for e in MS for v in edges[e]}
        for MT in MT_list:
            if any(e in MS_set for e in MT):
                continue
            M = MS + MT
            n2 = sum(1 for e in MT for v in edges[e] if v in MS_verts)
            inter_cnt = sum(1 for e in M if t[e] == 2)
            slack = 3*len(M) + inter_cnt - sum_ST - n2
            if slack < 0:
                continue
            M_mask = sum(1 << e for e in M)
            F_mask = ((1 << m) - 1) ^ M_mask
            max_deg = [2 - t[e] for e in range(m)]
            poly = compute_PF_poly(edges, inc, F_mask, max_deg)
            if poly:
                return False, (MS, MT, slack, len(poly))
    return True, None

def mul_mod_x3(poly, terms):
    res = defaultdict(int)
    for mon, c in poly.items():
        for edges_t, tc in terms:
            nm = mon
            ok = True
            for e in edges_t:
                cur = (nm >> (2*e)) & 3
                if cur + 1 > 2:
                    ok = False; break
                nm += (1 << (2*e))
            if ok:
                res[nm] += c * tc
    return {k: v for k, v in res.items() if v != 0}

def main():
    t0 = time.time()
    print(f"Python {sys.version.split()[0]}")
    print("\n[1] Boundary Tests: |V|=2,4 multigraphs")
    for name, edges in BOUNDARY_MULTI.items():
        inc = get_inc(edges)
        m = len(edges)
        p0 = compute_PF_poly(edges, inc, (1<<m)-1, [2]*m)
        print(f"  {name:10s}: |V|={len(inc)}, |E|={m}, R_empty={list(p0.values())}")

    print("\n[2] Boundary Test: K3,3 (bipartite, |V|=6, R_empty=0)")
    inc_k33 = get_inc(K33_EDGES)
    k33_zero, k33_unsat = 0, 0
    for sm in range(1, 1<<9):
        es = [e for e in range(9) if (sm >> e) & 1]
        ms = all_matchings(K33_EDGES, es)
        nu = max(len(M) for M in ms)
        min_k = (len(es) + 2) // 3
        nz = any(compute_PF_poly(K33_EDGES, inc_k33, ((1<<9)-1)^sum(1<<e for e in M), [2-((sm>>e)&1) for e in range(9)])
                 for M in ms if len(M) >= min_k)
        if not nz:
            k33_zero += 1
            if len(es) < 3*nu: k33_unsat += 1
    print(f"  K3,3: full-order R_S=0 count={k33_zero}, unsaturated={k33_unsat}")

    print("\n[3] Out-of-bounds Stress Test: G8 (has odd 3-edge-cut, non-3-paintable)")
    inc8 = get_inc(G8_EDGES)
    g8_zero = []
    for sm in range(1, 1<<12):
        es = [e for e in range(12) if (sm >> e) & 1]
        ms = all_matchings(G8_EDGES, es)
        nu = max(len(M) for M in ms)
        min_k = (len(es) + 2) // 3
        nz = any(compute_PF_poly(G8_EDGES, inc8, ((1<<12)-1)^sum(1<<e for e in M), [2-((sm>>e)&1) for e in range(12)])
                 for M in ms if len(M) >= min_k)
        if not nz:
            g8_zero.append((sm, es, nu))
    g8_unsat = [x for x in g8_zero if len(x[1]) < 3*x[2]]
    print(f"  G8: full-order R_S=0 count={len(g8_zero)}, unsaturated={len(g8_unsat)}")
    sm, es, nu = g8_unsat[0]
    ok_3584, _ = check_R_ST(G8_EDGES, inc8, sm, 3584)
    ok_loop, wit_loop = check_R_ST(G8_EDGES, inc8, 3584, 3584)
    print(f"  G8 unsat S={sm} (|S|={len(es)}, nu={nu}): R_{{3876,3584}}=0? {ok_3584}; R_{{3584,3584}}=0? {ok_loop} (wit={wit_loop})")
    g8_del_e = [e for e in range(12) if not compute_PF_poly(G8_EDGES, inc8, ((1<<12)-1)^(1<<e), [2]*12)]
    print(f"  G8 edges with R_{{e}}=0 (AT(L(G8-e))>=4): {g8_del_e}")

    print("\n[4] Main Benchmark: G14_43 (c4ec, R_empty=0)")
    inc14 = get_inc(G14_43_EDGES)
    for T in [7, 8193, 12289, 1581056]:
        ok, wit = check_R_ST(G14_43_EDGES, inc14, 8193, T)
        print(f"  S=8193 vs T={T:7d}: R_{{S,T}}=0? {ok}, wit={wit}")
    for T in [56, 16392, 20488, 212992]:
        ok, wit = check_R_ST(G14_43_EDGES, inc14, 16392, T)
        print(f"  S=16392 vs T={T:7d}: R_{{S,T}}=0? {ok}, wit={wit}")

    # 3-Port algebra verification at vertex 4
    F_m4 = ((1<<21)-1) ^ ((1<<0)|(1<<12)|(1<<13))
    Q = compute_PF_poly(G14_43_EDGES, inc14, F_m4, [2]*21)
    p1Q = mul_mod_x3(Q, [((1,2), 1)])
    p2Q = mul_mod_x3(Q, [((19,20), 1)])
    p3Q = mul_mod_x3(Q, [((3,14), 1)])
    s3Q = mul_mod_x3(Q, [((3,), 1), ((14,), 1)])
    eq_p2 = mul_mod_x3(Q, [((19,20), 1), ((19,3), -1), ((19,14), -1), ((20,3), -1), ((20,14), -1)])
    print(f"  3-Port Q (G14_43 - v4): |Q|={len(Q)}, |p1Q|={len(p1Q)}, |p2Q|={len(p2Q)}, |p3Q|={len(p3Q)}, |s3Q|={len(s3Q)}, |(p2-s2*s3)Q|={len(eq_p2)}")
    print(f"\nCompleted in {time.time()-t0:.2f}s.")

if __name__ == "__main__":
    main()

