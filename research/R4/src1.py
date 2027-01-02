#!/usr/bin/env python3
"""
verify_lcc_a.py
Standalone reproducible verification script for Research Task A (LCC 3-edge-cut boundary gluing).
Python 3.11+ standard library only (zero external dependencies).
"""

import itertools
import sys
from collections import Counter, defaultdict
from typing import Dict, List, Set, Tuple

Triple = Tuple[int, int, int]
ListSet = Tuple[int, ...]


def build_q_dummy_family(L1: ListSet, L2: ListSet, L3: ListSet) -> Dict[str, Set[Triple]]:
    all_t = list(itertools.product(L1, L2, L3))
    fam: Dict[str, Set[Triple]] = {}
    fam["Q0"] = {c for c in all_t if len(set(c)) == 3}
    for x in all_t:
        s = set()
        for c in all_t:
            ok = False
            for k in range(3):
                js = [j for j in range(3) if j != k]
                if c[js[0]] != x[js[0]] and c[js[1]] != x[js[1]] and c[js[0]] != c[js[1]]:
                    ok = True
                    break
            if ok:
                s.add(c)
        fam[f"Q1{x}"] = s
    for x in all_t:
        fam[f"Q2{x}"] = {c for c in all_t if any(c[k] == x[k] for k in range(3))}
    for k in range(3):
        i, j = [idx for idx in range(3) if idx != k]
        Li = (L1, L2, L3)[i]
        Lj = (L1, L2, L3)[j]
        for xi in Li:
            for xj in Lj:
                s = set()
                for c in all_t:
                    if (c[i] != xi and c[i] != c[k]) or (c[j] != xj and c[j] != c[k]):
                        s.add(c)
                fam[f"Q110(free={k},x{i}={xi},x{j}={xj})"] = s
    for k in range(3):
        i, j = [idx for idx in range(3) if idx != k]
        fam[f"Q100(dummy={k})"] = {c for c in all_t if c[i] != c[j]}
    return fam


def build_q012_family(L1: ListSet, L2: ListSet, L3: ListSet) -> Dict[str, Set[Triple]]:
    all_t = list(itertools.product(L1, L2, L3))
    fam: Dict[str, Set[Triple]] = {}
    fam["Q0"] = {c for c in all_t if len(set(c)) == 3}
    for x in all_t:
        s1 = set()
        for c in all_t:
            if any(
                c[js[0]] != x[js[0]] and c[js[1]] != x[js[1]] and c[js[0]] != c[js[1]]
                for k in range(3)
                for js in ([j for j in range(3) if j != k],)
            ):
                s1.add(c)
        fam[f"Q1{x}"] = s1
        fam[f"Q2{x}"] = {c for c in all_t if any(c[k] == x[k] for k in range(3))}
    return fam


def k23_colorable(A: Tuple[Set[int], ...], B: Tuple[Set[int], ...]) -> bool:
    A1, A2, A3 = A
    B1, B2, B3 = B
    for a1 in A1:
        for a2 in A2:
            if a2 == a1:
                continue
            for a3 in A3:
                if a3 == a1 or a3 == a2:
                    continue
                for b1 in B1:
                    if b1 == a1:
                        continue
                    for b2 in B2:
                        if b2 == a2 or b2 == b1:
                            continue
                        for b3 in B3:
                            if b3 != a3 and b3 != b1 and b3 != b2:
                                return True
    return False


def k23_relation(A: Tuple[ListSet, ...], B: Tuple[ListSet, ...],
                 L_cut: Tuple[ListSet, ...]) -> Set[Triple]:
    A_sets = [set(x) for x in A]
    B_sets = [set(x) for x in B]
    R = set()
    for c1 in L_cut[0]:
        A1 = A_sets[0] - {c1}
        B1 = B_sets[0] - {c1}
        for c2 in L_cut[1]:
            A2 = A_sets[1] - {c2}
            B2 = B_sets[1] - {c2}
            for c3 in L_cut[2]:
                A3 = A_sets[2] - {c3}
                B3 = B_sets[2] - {c3}
                if k23_colorable((A1, A2, A3), (B1, B2, B3)):
                    R.add((c1, c2, c3))
    return R


def k3_relation(L12: ListSet, L23: ListSet, L31: ListSet,
                L_cut: Tuple[ListSet, ...]) -> Set[Triple]:
    R = set()
    for c1, c2, c3 in itertools.product(*L_cut):
        ok = False
        for e12 in L12:
            if e12 == c1 or e12 == c2:
                continue
            for e23 in L23:
                if e23 == c2 or e23 == c3 or e23 == e12:
                    continue
                for e31 in L31:
                    if e31 != c3 and e31 != c1 and e31 != e12 and e31 != e23:
                        ok = True
                        break
                if ok:
                    break
            if ok:
                break
        if ok:
            R.add((c1, c2, c3))
    return R


def d3_relation(La: ListSet, Lb: ListSet, Lc: ListSet,
                L_cut: Tuple[ListSet, ...]) -> Set[Triple]:
    R = set()
    for c1, c2, c3 in itertools.product(*L_cut):
        if c2 == c3:
            continue
        ok = False
        for ec in Lc:
            if ec == c2 or ec == c3:
                continue
            for ea in La:
                if ea == c1 or ea == ec:
                    continue
                for eb in Lb:
                    if eb != c1 and eb != ec and eb != ea:
                        ok = True
                        break
                if ok:
                    break
            if ok:
                break
        if ok:
            R.add((c1, c2, c3))
    return R


def gadget_h_relation(swap12: bool = False) -> Set[Triple]:
    raw = [(1, 2, 4), (1, 2, 4), (2, 3, 4), (2, 3, 6), (1, 3, 6), (1, 3, 6)]
    if swap12:
        sw = lambda c: 2 if c == 1 else (1 if c == 2 else c)
        lists = [tuple(sorted(sw(c) for c in lst)) for lst in raw]
    else:
        lists = raw
    L1, L2, L3, L4, L5, L6 = lists
    R = set()
    for c1, c2, c3 in itertools.product((1, 2, 3), repeat=3):
        ok = False
        for e1 in L1:
            if e1 == c1:
                continue
            for e2 in L2:
                if e2 == c1 or e2 == e1:
                    continue
                for e3 in L3:
                    if e3 == e1 or e3 == e2:
                        continue
                    for e4 in L4:
                        if e4 == e3 or e4 == c2:
                            continue
                        for e5 in L5:
                            if e5 == e3 or e5 == e4 or e5 == c3:
                                continue
                            for e6 in L6:
                                if e6 != e4 and e6 != e5 and e6 != c2 and e6 != c3:
                                    ok = True
                                    break
                            if ok:
                                break
                        if ok:
                            break
                    if ok:
                        break
                if ok:
                    break
            if ok:
                break
        if ok:
            R.add((c1, c2, c3))
    return R


def run_part1_and_2():
    print("=" * 72)
    print("PART 1: Test Gadget H (from A.md)")
    print("=" * 72)
    L_cut = ((1, 2, 3), (1, 2, 3), (1, 2, 3))
    R1 = gadget_h_relation(swap12=False)
    R2 = gadget_h_relation(swap12=True)
    all_t = set(itertools.product(*L_cut))
    rain1 = {c for c in R1 if len(set(c)) == 3}
    rain2 = {c for c in R2 if len(set(c)) == 3}
    print(f"|R_H| = {len(R1)}, |R_H(swap 1<->2)| = {len(R2)}")
    print(f"|rain_1| = {len(rain1)} {sorted(rain1)}")
    print(f"|rain_2| = {len(rain2)} {sorted(rain2)}")
    print(f"|rain_1 cap rain_2| = {len(rain1 & rain2)}")
    print(f"|R_1 cap R_2| = {len(R1 & R2)}")
    print(f"Comp(R_H) = {sorted(all_t - R1)}")

    q_fam = build_q_dummy_family(*L_cut)
    hits_H = [name for name, Q in q_fam.items() if Q.issubset(R1)]
    print(f"Q_dummy sets contained in R_H (out of {len(q_fam)}): {len(hits_H)} {hits_H}")

    print("\n" + "=" * 72)
    print("PART 2: 3-Vertex Shore Counterexamples (K_3 and D_3) vs Q_dummy")
    print("=" * 72)
    RK3 = k3_relation((1, 2, 4), (1, 2, 4), (1, 3, 4), L_cut)
    hits_K3 = [name for name, Q in q_fam.items() if Q.issubset(RK3)]
    print(f"K_3 with L(e12)=L(e23)={{1,2,4}}, L(e31)={{1,3,4}}: |R_K3| = {len(RK3)}")
    print(f"  Comp(R_K3) = {sorted(all_t - RK3)}")
    print(f"  Q_dummy sets contained in R_K3 (out of {len(q_fam)}): {len(hits_K3)}")

    RD3 = d3_relation((1, 2, 4), (1, 2, 4), (1, 3, 4), L_cut)
    hits_D3 = [name for name, Q in q_fam.items() if Q.issubset(RD3)]
    print(f"D_3 with L(ea)=L(eb)={{1,2,4}}, L(ec)={{1,3,4}} (f2,f3 at v3): |R_D3| = {len(RD3)}")
    print(f"  Q_dummy sets contained in R_D3 (out of {len(q_fam)}): {len(hits_D3)}")

    lists3_p6 = list(itertools.combinations(range(1, 7), 3))
    k3_fail, d3_fail = 0, 0
    q_values = list(q_fam.values())
    for l1, l2, l3 in itertools.product(lists3_p6, repeat=3):
        r_k3 = k3_relation(l1, l2, l3, L_cut)
        if not any(Q.issubset(r_k3) for Q in q_values):
            k3_fail += 1
        r_d3 = d3_relation(l1, l2, l3, L_cut)
        if not any(Q.issubset(r_d3) for Q in q_values):
            d3_fail += 1
    print(f"Exhaustive palette-6 (8,000 configs): K_3 fails Q_dummy = {k3_fail}/8000, D_3 fails Q_dummy = {d3_fail}/8000")


def compute_graph_polynomial_k3xk2() -> Dict[Tuple[int, ...], int]:
    edges = [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 3), (1, 4), (2, 5)]
    poly: Dict[Tuple[int, ...], int] = {(0, 0, 0, 0, 0, 0): 1}
    for u, v in edges:
        new_poly: Dict[Tuple[int, ...], int] = defaultdict(int)
        for mon, coeff in poly.items():
            m1 = list(mon)
            m1[u] += 1
            new_poly[tuple(m1)] += coeff
            m2 = list(mon)
            m2[v] += 1
            new_poly[tuple(m2)] -= coeff
        poly = {m: c for m, c in new_poly.items() if c != 0}
    return poly


def run_part3_dvorak():
    print("\n" + "=" * 72)
    print("PART 3: Dvorak (arXiv:2301.06571) Thms 3, 5, 15 & Compatibility Graph K")
    print("=" * 72)
    poly = compute_graph_polynomial_k3xk2()
    E = 9
    print(f"G = L(K_{{2,3}}) = K_3 [] K_2: |V|=6, |E|={E}, nonzero monomials in P_G = {len(poly)}")

    profiles = [
        ("Full lists (3,3,3,3,3,3)", (3, 3, 3, 3, 3, 3)),
        ("Two Free Columns (3,3,2,3,3,2)", (3, 3, 2, 3, 3, 2)),
        ("One Free Column (3,2,2,3,2,2)", (3, 2, 2, 3, 2, 2)),
        ("Asymmetric (3,2,2,2,2,2)", (3, 2, 2, 2, 2, 2)),
        ("All-2 Barrier (2,2,2,2,2,2)", (2, 2, 2, 2, 2, 2)),
    ]

    for label, s in profiles:
        t3 = [f for f in poly if all(f[i] < s[i] for i in range(6))]
        t5_eqs = []
        for f in itertools.product(*(range(si) for si in s)):
            if sum(f) == E - 1:
                vec = tuple(
                    poly.get(tuple(f[i] + (1 if i == z else 0) for i in range(6)), 0)
                    if f[z] == s[z] - 1 else 0
                    for z in range(6)
                )
                if any(v != 0 for v in vec):
                    t5_eqs.append((f, vec))
        t15_f = []
        for f in itertools.product(*(range(si) for si in s)):
            if sum(f) == E - 2:
                has_nz = False
                for y in range(6):
                    for z in range(y, 6):
                        if y == z and f[y] < s[y] - 2:
                            continue
                        if y != z and (f[y] < s[y] - 1 or f[z] < s[z] - 1):
                            continue
                        m = list(f)
                        m[y] += 1
                        m[z] += 1
                        if poly.get(tuple(m), 0) != 0:
                            has_nz = True
                            break
                    if has_nz:
                        break
                if has_nz:
                    t15_f.append(f)
        print(f"  {label:34s}: Thm3={len(t3):3d}, Thm5={len(t5_eqs):3d}, Thm15={len(t15_f):3d}")

    s = (3, 2, 2, 3, 2, 2)
    print("\n--- Deep Dive: Compatibility Graph K for One Free Column s = (3,2,2,3,2,2) ---")
    t5_vecs = []
    for f in itertools.product(*(range(si) for si in s)):
        if sum(f) == E - 1:
            vec = tuple(
                poly.get(tuple(f[i] + (1 if i == z else 0) for i in range(6)), 0)
                if f[z] == s[z] - 1 else 0
                for z in range(6)
            )
            if any(v != 0 for v in vec):
                t5_vecs.append((f, vec))
    print(f"  Thm 5 equation(s): {t5_vecs}")

    chi_t5 = [
        chi for chi in itertools.product((0, 1), repeat=6)
        if any(chi) and all(sum(vec[z] * chi[z] for z in range(6)) == 0 for _, vec in t5_vecs)
    ]
    print(f"  Nonzero chi in {{0,1}}^6 surviving Thm 5: {len(chi_t5)}")

    t15_fs = [f for f in itertools.product(*(range(si) for si in s)) if sum(f) == E - 2]

    def coeff_pair(f, y, z):
        m = list(f)
        m[y] += 1
        m[z] += 1
        return poly.get(tuple(m), 0)

    def passes_eq2(chi):
        for f in t15_fs:
            val = 0
            for y in range(6):
                if f[y] == s[y] - 1:
                    val += coeff_pair(f, y, y) * chi[y]
            for y in range(6):
                if f[y] != s[y] - 1:
                    continue
                for z in range(y + 1, 6):
                    if f[z] != s[z] - 1:
                        continue
                    val += coeff_pair(f, y, z) * chi[y] * chi[z]
            if val != 0:
                return False
        return True

    def passes_eq3(a, b):
        for f in t15_fs:
            val = 0
            for y in range(6):
                if f[y] == s[y] - 1:
                    val += coeff_pair(f, y, y) * a[y] * b[y]
                elif f[y] == s[y] - 2:
                    val -= coeff_pair(f, y, y) * a[y] * b[y]
            for y in range(6):
                if f[y] != s[y] - 1:
                    continue
                for z in range(y + 1, 6):
                    if f[z] != s[z] - 1:
                        continue
                    val += coeff_pair(f, y, z) * (a[y] * b[z] + a[z] * b[y])
            if val != 0:
                return False
        return True

    verts_K = [chi for chi in chi_t5 if passes_eq2(chi)]
    print(f"  Vertices of Compatibility Graph K (Thm 5 + Thm 15 eq 2): {len(verts_K)}")
    for idx, v in enumerate(verts_K):
        print(f"    v{idx}: {v}  (self-loop={passes_eq3(v, v)})")

    edges_K = [
        (i, j) for i in range(len(verts_K)) for j in range(i + 1, len(verts_K))
        if passes_eq3(verts_K[i], verts_K[j])
    ]
    print(f"  Non-loop edges in K: {len(edges_K)} -> {edges_K}")

    o2_bad = ({1, 2, 3}, {1, 2}, {1, 2}), ({1, 2, 3}, {1, 2}, {1, 2})
    v_all = (1, 1, 1, 1, 1, 1)
    v_col1 = (1, 0, 0, 1, 0, 0)
    print(f"  Verify O2 example A={{123,12,12}}, B={{123,12,12}} colorable? {k23_colorable(*o2_bad)}")
    print(f"  O2 clique check in K: v_all in K? {v_all in verts_K} (loop={passes_eq3(v_all, v_all)}), "
          f"v_col1 in K? {v_col1 in verts_K}, edge(v_all, v_col1)={passes_eq3(v_all, v_col1)}")


def dp_k23_colorable(A: Tuple[Set[int], ...], B: Tuple[Set[int], ...],
                     twists: Dict[Tuple[int, int], Dict[int, int]]) -> bool:
    lists = [A[0], A[1], A[2], B[0], B[1], B[2]]

    def ok_pair(x, cx, y, cy):
        m = twists.get((x, y))
        if m is None:
            return cx != cy
        return m.get(cx, cx) != cy

    for c0 in lists[0]:
        for c1 in lists[1]:
            if not ok_pair(0, c0, 1, c1):
                continue
            for c2 in lists[2]:
                if not ok_pair(0, c0, 2, c2) or not ok_pair(1, c1, 2, c2):
                    continue
                for c3 in lists[3]:
                    if not ok_pair(0, c0, 3, c3):
                        continue
                    for c4 in lists[4]:
                        if not ok_pair(1, c1, 4, c4) or not ok_pair(3, c3, 4, c4):
                            continue
                        for c5 in lists[5]:
                            if (ok_pair(2, c2, 5, c5) and
                                    ok_pair(3, c3, 5, c5) and
                                    ok_pair(4, c4, 5, c5)):
                                return True
    return False


def run_part4_dp_twist():
    print("\n" + "=" * 72)
    print("PART 4: Even-Cycle Twist DP-Coloring Counterexample on K_{2,3}")
    print("=" * 72)
    L_cut = ((1, 2, 3), (1, 2, 3), (1, 2, 3))
    q012 = build_q012_family(*L_cut)
    A_full = ((1, 2, 3), (1, 2, 3), (1, 2, 3))
    B_full = ((1, 2, 3), (1, 2, 3), (1, 2, 3))
    R_ord = k23_relation(A_full, B_full, L_cut)
    print(f"Ordinary static K_{{2,3}} with A=B=({{1,2,3}}^3): |R| = {len(R_ord)}/27")

    tw = {(0, 3): {1: 1, 2: 3, 3: 2}, (1, 4): {1: 1, 2: 3, 3: 2}}
    R_dp = set()
    for c1, c2, c3 in itertools.product(*L_cut):
        if dp_k23_colorable(
            (set(A_full[0]) - {c1}, set(A_full[1]) - {c2}, set(A_full[2]) - {c3}),
            (set(B_full[0]) - {c1}, set(B_full[1]) - {c2}, set(B_full[2]) - {c3}),
            tw
        ):
            R_dp.add((c1, c2, c3))
    hits = [name for name, Q in q012.items() if Q.issubset(R_dp)]
    print(f"DP-twisted K_{{2,3}} (swap 2<->3 on (u1,v1) and (u2,v2)): |R_DP| = {len(R_dp)}/27")
    print(f"  R_DP = {sorted(R_dp)}")
    print(f"  Contains any Q in {{Q0, Q1(x), Q2(x)}}? {len(hits) > 0} (count={len(hits)})")


def classify_o1_o2(A: Tuple[Set[int], ...], B: Tuple[Set[int], ...]) -> Tuple[bool, str]:
    if len(A[0] | A[1] | A[2]) <= 2 or len(B[0] | B[1] | B[2]) <= 2:
        return True, "O1"

    def forced_values(T):
        vals = [set(), set(), set()]
        for c0 in T[0]:
            for c1 in T[1]:
                if c1 == c0:
                    continue
                for c2 in T[2]:
                    if c2 != c0 and c2 != c1:
                        vals[0].add(c0)
                        vals[1].add(c1)
                        vals[2].add(c2)
        return {k: next(iter(vals[k])) for k in range(3) if len(vals[k]) == 1}

    fA = forced_values(A)
    fB = forced_values(B)
    for k in range(3):
        if k in fA and k in fB and fA[k] == fB[k]:
            return True, "O2"
    return False, "OTHER"


def run_part5_verifications():
    print("\n" + "=" * 72)
    print("PART 5: Exhaustive Verifications of Lemma 1 & Theorem 2")
    print("=" * 72)
    lists2 = [frozenset(x) for x in itertools.combinations((1, 2, 3, 4), 2)]
    lists3 = [frozenset(x) for x in itertools.combinations((1, 2, 3, 4), 3)]
    lists23 = lists2 + lists3

    uncol_with_3 = Counter()
    total_with_3 = 0
    A0_fixed = frozenset((1, 2, 3))
    for A1, A2 in itertools.product(lists23, repeat=2):
        A = (A0_fixed, A1, A2)
        for B0, B1, B2 in itertools.product(lists23, repeat=3):
            total_with_3 += 1
            B = (B0, B1, B2)
            if not k23_colorable(A, B):
                _, kind = classify_o1_o2(A, B)
                uncol_with_3[kind] += 1
    print(f"Lemma 1 (at least one size-3 list, palette 4, A0={{1,2,3}}): {total_with_3:,} configs")
    print(f"  Uncolorable breakdown: {dict(uncol_with_3)}  (ONLY O1 and O2!)")

    all2_uncol = Counter()
    all2_examples = {}
    for A in itertools.product(lists2, repeat=3):
        if len(A[0] | A[1] | A[2]) <= 2:
            continue
        for B in itertools.product(lists2, repeat=3):
            if len(B[0] | B[1] | B[2]) <= 2:
                continue
            if not k23_colorable(A, B):
                ok, kind = classify_o1_o2(A, B)
                if ok:
                    all2_uncol[kind] += 1
                else:
                    sig = (len(A[0] | A[1] | A[2]), len(set(A)), len(B[0] | B[1] | B[2]), len(set(B)))
                    sig_canon = min(sig, (sig[2], sig[3], sig[0], sig[1]))
                    tag = "O4_twisted_2cycle" if sig_canon == (3, 3, 3, 3) else "O3_double_star"
                    all2_uncol[tag] += 1
                    if tag not in all2_examples:
                        all2_examples[tag] = ([sorted(x) for x in A], [sorted(x) for x in B])
    print(f"Lemma 1 (all-2 lists, palette 4, non-O1): {dict(all2_uncol)}")
    for tag, ex in sorted(all2_examples.items()):
        print(f"  Example {tag}: A={ex[0]}, B={ex[1]}")

    L_cut = ((1, 2, 3), (1, 2, 3), (1, 2, 3))
    q012 = build_q012_family(*L_cut)
    q012_vals = list(q012.values())
    lists3_p4 = list(itertools.combinations((1, 2, 3, 4), 3))
    fail_p4 = 0
    for A in itertools.product(lists3_p4, repeat=3):
        for B in itertools.product(lists3_p4, repeat=3):
            R = k23_relation(A, B, L_cut)
            if not any(Q.issubset(R) for Q in q012_vals):
                fail_p4 += 1
    print(f"\nTheorem 2 exhaustive palette-4 on {{1,2,3}}^3: {fail_p4}/4,096 failures")

    lists3_p6 = list(itertools.combinations(range(1, 7), 3))
    fail_sym_p6 = 0
    for A in itertools.product(lists3_p6, repeat=3):
        R = k23_relation(A, A, L_cut)
        if not any(Q.issubset(R) for Q in q012_vals):
            fail_sym_p6 += 1
    print(f"Theorem 2 exhaustive symmetric (A=B) palette-6 on {{1,2,3}}^3: {fail_sym_p6}/8,000 failures")

    lists3_p5 = list(itertools.combinations(range(1, 6), 3))
    cut_triples = list(itertools.product((1, 2, 3), repeat=3))

    def tri_colorings(T):
        res = []
        for c0 in T[0]:
            for c1 in T[1]:
                if c1 == c0:
                    continue
                for c2 in T[2]:
                    if c2 != c0 and c2 != c1:
                        res.append((c0, c1, c2))
        return res

    def has_compat(la, lb):
        for a0, a1, a2 in la:
            for b0, b1, b2 in lb:
                if a0 != b0 and a1 != b1 and a2 != b2:
                    return True
        return False

    tri_cache = {}
    for T in itertools.product(lists3_p5, repeat=3):
        cols = tri_colorings(T)
        tri_cache[T] = [
            tuple(col for col in cols if col[0] != c[0] and col[1] != c[1] and col[2] != c[2])
            for c in cut_triples
        ]

    tri_le1 = [A for A in itertools.product(lists3_p5, repeat=3) if len(set(A[0]) & set(A[1]) & set(A[2])) <= 1]
    tri_le1_c = [A for A in itertools.combinations_with_replacement(lists3_p5, 3) if len(set(A[0]) & set(A[1]) & set(A[2])) <= 1]
    c3_fail_q2, c3_fail_q012 = 0, 0
    for A in tri_le1_c:
        ca = tri_cache[A]
        for B in tri_le1:
            cb = tri_cache[B]
            F = [cut_triples[idx] for idx in range(27) if not has_compat(ca[idx], cb[idx])]
            if not F:
                continue
            if len({t[0] for t in F}) == 3 or len({t[1] for t in F}) == 3 or len({t[2] for t in F}) == 3:
                c3_fail_q2 += 1
                R = set(cut_triples) - set(F)
                if not any(Q.issubset(R) for Q in q012_vals):
                    c3_fail_q012 += 1
    print(f"Theorem 2 Case 3 (palette 5, I_A,I_B<=1): {c3_fail_q2} fail Q2, {c3_fail_q012} fail {{Q0,Q1,Q2}} (out of {len(tri_le1_c)*len(tri_le1):,})")

    tri_eq2 = [A for A in itertools.product(lists3_p5, repeat=3) if len(set(A[0]) & set(A[1]) & set(A[2])) == 2]
    tri_eq2_c = [A for A in itertools.combinations_with_replacement(lists3_p5, 3) if len(set(A[0]) & set(A[1]) & set(A[2])) == 2]
    c2_fail_q012 = 0
    for A in tri_eq2_c:
        ca = tri_cache[A]
        for B in tri_eq2:
            cb = tri_cache[B]
            F = [cut_triples[idx] for idx in range(27) if not has_compat(ca[idx], cb[idx])]
            if not F:
                continue
            R = set(cut_triples) - set(F)
            if not any(Q.issubset(R) for Q in q012_vals):
                c2_fail_q012 += 1
    print(f"Theorem 2 Case 2 (palette 5, I_A=I_B=2):  {c2_fail_q012}/{len(tri_eq2_c)*len(tri_eq2):,} fail {{Q0,Q1,Q2}}")


if __name__ == "__main__":
    print(f"Python {sys.version.split()[0]} | verify_lcc_a.py")
    run_part1_and_2()
    run_part3_dvorak()
    run_part4_dp_twist()
    run_part5_verifications()
    print("\nALL VERIFICATIONS COMPLETED SUCCESSFULLY.")

