#!/usr/bin/env python3
"""
Independent short checker for the P0 width-<=3 strip compression certificate.
1. Verifies all 126 right-S_q-canonical atoms directly by edge-by-edge 3-edge-coloring.
2. Verifies witness acyclicity & exact distance sum for all 3,605 canonical states.
3. Directly edge-by-edge 3-edge-colors all K=22 maximum witnesses and all (p,q) group-max witnesses,
   checking degree-3, looplessness, zero wires, port partition, and exact full named 3-coloring relation.
4. Independently verifies closure & distance triangle inequality across all 336,523 canonical transitions.
"""
import itertools
import time
from pathlib import Path

CERT_DIR = Path("artifacts/file_generation/ttl=63d/intermediate/cert")

PERMS = {
    0: [()],
    1: [(0,)],
    2: [(0, 1), (1, 0)],
    3: [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)],
}
POW3 = [1, 3, 9, 27, 81, 243, 729]

def build_orbit_tables():
    tables = {}
    for k in range(7):
        t2o = {}
        idx2o = [-1] * POW3[k]
        o2idx = []
        o_canon = []
        c2o = {}
        for idx, tup in enumerate(itertools.product((0, 1, 2), repeat=k)):
            c0, c1, c2 = tup.count(0), tup.count(1), tup.count(2)
            if (c0 & 1) != (c1 & 1) or (c1 & 1) != (c2 & 1):
                continue
            mp = {}
            nxt = 0
            canon = []
            for x in tup:
                if x not in mp:
                    mp[x] = nxt
                    nxt += 1
                canon.append(mp[x])
            canon = tuple(canon)
            if canon not in c2o:
                c2o[canon] = len(o2idx)
                o2idx.append([])
                o_canon.append("".join(str(x) for x in canon))
            oid = c2o[canon]
            t2o[tup] = oid
            idx2o[idx] = oid
            o2idx[oid].append(idx)
        tables[k] = (t2o, idx2o, o2idx, o_canon)
    return tables

ORBITS = build_orbit_tables()

def parse_edges(s):
    if s == "-":
        return []
    return [(int(u), int(v)) for u, v in (tok.split("-") for tok in s.split(";"))]

def parse_attach(s):
    return [] if s == "-" else [int(x) for x in s.split(",")]

def parse_wires(s):
    if s == "-":
        return ()
    out = []
    for tok in s.split(","):
        l, r = tok.split("-")
        out.append((int(l[1:]), int(r[1:])))
    return tuple(sorted(out))

def direct_color_and_check_graph(n, p, q, int_edges, left_att, right_att, wires):
    assert len(left_att) == p and len(right_att) == q
    deg = [0] * n
    for u, v in int_edges:
        assert 0 <= u < n and 0 <= v < n and u != v, f"Invalid/loop edge {(u, v)}"
        deg[u] += 1
        deg[v] += 1
    wire_l = {l: r for l, r in wires}
    wire_r = {r: l for l, r in wires}
    for i, v in enumerate(left_att):
        if v == -1:
            assert i in wire_l
        else:
            assert 0 <= v < n and i not in wire_l
            deg[v] += 1
    for j, v in enumerate(right_att):
        if v == -1:
            assert j in wire_r
        else:
            assert 0 <= v < n and j not in wire_r
            deg[v] += 1
    for v in range(n):
        assert deg[v] == 3, f"Vertex {v} has degree {deg[v]} != 3"

    parent = list(range(n))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for u, v in int_edges:
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
    comp_has_port = {find(v) for v in left_att + right_att if v != -1}
    for v in range(n):
        assert find(v) in comp_has_port, f"Portless component containing vertex {v}"

    raw_part = []
    for i in range(p):
        raw_part.append(("V", find(left_att[i])) if left_att[i] != -1 else ("W", i))
    for j in range(q):
        raw_part.append(("V", find(right_att[j])) if right_att[j] != -1 else ("W", wire_r[j]))
    mp, nxt, part_str = {}, 0, ""
    for x in raw_part:
        if x not in mp:
            mp[x] = nxt
            nxt += 1
        part_str += str(mp[x])

    all_e = []
    port_edge_idx = {}
    for i, v in enumerate(left_att):
        if v != -1:
            port_edge_idx[i] = len(all_e)
            all_e.append((v, -1))
    for j, v in enumerate(right_att):
        if v != -1:
            port_edge_idx[p + j] = len(all_e)
            all_e.append((v, -1))
    num_port_e = len(all_e)
    all_e.extend(int_edges)
    E = len(all_e)
    v_inc = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(all_e):
        v_inc[u].append(ei)
        if v >= 0:
            v_inc[v].append(ei)

    def can_extend(fixed_port_colors):
        e_col = [-1] * E
        v_used = [0] * n
        v_uncol = [3] * n
        trail = []

        def assign(ei, c):
            u, v = all_e[ei]
            bit = 1 << c
            if (v_used[u] & bit) or (v >= 0 and (v_used[v] & bit)):
                return False
            e_col[ei] = c
            v_used[u] |= bit
            v_uncol[u] -= 1
            if v >= 0:
                v_used[v] |= bit
                v_uncol[v] -= 1
            trail.append(ei)
            return True

        def undo(mark):
            while len(trail) > mark:
                ei = trail.pop()
                c = e_col[ei]
                bit = 1 << c
                u, v = all_e[ei]
                e_col[ei] = -1
                v_used[u] ^= bit
                v_uncol[u] += 1
                if v >= 0:
                    v_used[v] ^= bit
                    v_uncol[v] += 1

        def propagate():
            changed = True
            while changed:
                changed = False
                for v in range(n):
                    if v_uncol[v] == 1:
                        rem = 7 ^ v_used[v]
                        c = 0 if rem == 1 else (1 if rem == 2 else 2)
                        for ei in v_inc[v]:
                            if e_col[ei] == -1:
                                if not assign(ei, c):
                                    return False
                                changed = True
                                break
            return True

        for ei, c in enumerate(fixed_port_colors):
            if not assign(ei, c):
                return False
        if not propagate():
            return False

        def dfs():
            best_ei, best_opts, best_mask = -1, 4, 0
            for ei in range(num_port_e, E):
                if e_col[ei] == -1:
                    u, v = all_e[ei]
                    avail = 7 ^ (v_used[u] | v_used[v])
                    if avail == 0:
                        return False
                    cnt = (avail & 1) + ((avail >> 1) & 1) + ((avail >> 2) & 1)
                    if cnt < best_opts:
                        best_opts, best_ei, best_mask = cnt, ei, avail
                        if cnt == 1:
                            break
            if best_ei == -1:
                return True
            for c in range(3):
                if best_mask & (1 << c):
                    mark = len(trail)
                    if assign(best_ei, c) and propagate() and dfs():
                        return True
                    undo(mark)
            return False

        return dfs()

    k = p + q
    t2o, _, o2idx, _ = ORBITS[k]
    valid_tuples = set()
    for tup in itertools.product((0, 1, 2), repeat=k):
        if any(tup[l] != tup[p + r] for l, r in wires):
            continue
        fixed = [0] * num_port_e
        for pos, ei in port_edge_idx.items():
            fixed[ei] = tup[pos]
        if can_extend(fixed):
            valid_tuples.add(tup)

    rel_mask = 0
    for tup in valid_tuples:
        assert tup in t2o, f"Non-parity tuple {tup}!"
        rel_mask |= (1 << t2o[tup])
    expected_cnt = sum(len(o2idx[oid]) for oid in range(len(o2idx)) if rel_mask & (1 << oid))
    assert len(valid_tuples) == expected_cnt, "Relation is not S3-invariant!"
    return rel_mask, part_str

def state_to_rows(p, q, rel_mask):
    k = p + q
    nq = POW3[q]
    _, _, o2idx, _ = ORBITS[k]
    rows = [0] * POW3[p]
    m = rel_mask
    while m:
        lsb = m & -m
        oid = lsb.bit_length() - 1
        m ^= lsb
        for tup in o2idx[oid]:
            rows[tup // nq] |= (1 << (tup % nq))
    return rows

def precompute_orbit_perm(p, q):
    k = p + q
    _, idx2o, o2idx, _ = ORBITS[k]
    out = []
    for pL in PERMS[p]:
        for pR in PERMS[q]:
            new_to_old = list(pL) + [p + x for x in pR]
            omap = []
            for oid in range(len(o2idx)):
                tup = o2idx[oid][0]
                dig = [0] * k
                tmp = tup
                for i in range(k - 1, -1, -1):
                    dig[i] = tmp % 3
                    tmp //= 3
                ntup = 0
                for i in range(k):
                    ntup = ntup * 3 + dig[new_to_old[i]]
                omap.append(1 << idx2o[ntup])
            invR = [0] * q
            for j, x in enumerate(pR):
                invR[x] = j
            out.append((pL, pR, new_to_old, invR, omap))
    return out

ORBIT_PERMS = {(p, q): precompute_orbit_perm(p, q) for p in range(4) for q in range(4)}

def canonicalize_LR(p, q, rel_mask, part_str, wires):
    k = p + q
    best = None
    for pL, pR, new_to_old, invR, omap in ORBIT_PERMS[(p, q)]:
        # rel_mask
        nrel = 0
        m = rel_mask
        while m:
            lsb = m & -m
            nrel |= omap[lsb.bit_length() - 1]
            m ^= lsb
        # part
        mp, nxt, np = {}, 0, []
        for idx in new_to_old:
            ch = part_str[idx]
            if ch not in mp:
                mp[ch] = str(nxt)
                nxt += 1
            np.append(mp[ch])
        npart = "".join(np)
        # wires
        wdict = dict(wires)
        nw = tuple((i, invR[wdict[pL[i]]]) for i in range(p) if pL[i] in wdict)
        cand = (nrel, npart, nw)
        if best is None or cand < best:
            best = cand
    return (p, q, best[0], best[1], best[2])

def compose_py(p, r, q, rowsA, partA, wiresA, rowsB, partB, wiresB):
    # 1. DSU on p + r + q
    total = p + r + q
    parent = list(range(total))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    first = {}
    for i, ch in enumerate(partA):
        if ch in first:
            ra, rb = find(first[ch]), find(i)
            if ra != rb: parent[ra] = rb
        else:
            first[ch] = i
    first = {}
    for i, ch in enumerate(partB):
        idx = p + i
        if ch in first:
            ra, rb = find(first[ch]), find(idx)
            if ra != rb: parent[ra] = rb
        else:
            first[ch] = idx
    ext_roots = {find(i) for i in range(p)} | {find(p + r + j) for j in range(q)}
    for m in range(r):
        if find(p + m) not in ext_roots:
            return None

    # 2. Boolean matrix product
    np, nq = POW3[p], POW3[q]
    _, idx2o, _, _ = ORBITS[p + q]
    rel_mask = 0
    for cL in range(np):
        acc = 0
        rowA = rowsA[cL]
        while rowA:
            lsb = rowA & -rowA
            acc |= rowsB[lsb.bit_length() - 1]
            rowA ^= lsb
        if acc:
            base = cL * nq
            while acc:
                lsb = acc & -acc
                oid = idx2o[base + lsb.bit_length() - 1]
                assert oid >= 0
                rel_mask |= (1 << oid)
                acc ^= lsb
    if rel_mask == 0:
        return None

    # 3. Partition projection
    mp, nxt, np_list = {}, 0, []
    for idx in list(range(p)) + list(range(p + r, p + r + q)):
        rt = find(idx)
        if rt not in mp:
            mp[rt] = str(nxt)
            nxt += 1
        np_list.append(mp[rt])
    part_out = "".join(np_list)

    # 4. Wires
    wA = dict(wiresA)
    wB = dict(wiresB)
    wires_out = tuple((i, wB[wA[i]]) for i in range(p) if i in wA and wA[i] in wB)
    return (p, q, rel_mask, part_out, wires_out)

def main():
    t0 = time.time()
    atoms = []
    atoms_by_r = {0: [], 1: [], 2: [], 3: []}
    with open(CERT_DIR / "rcanon_atoms.tsv") as f:
        f.readline()
        for line in f:
            cols = line.rstrip("\n").split("\t")
            ra_id, n, p, q = int(cols[0]), int(cols[1]), int(cols[2]), int(cols[3])
            rel_mask, part, wires = int(cols[4], 16), cols[5], parse_wires(cols[6])
            int_edges, left_att, right_att = parse_edges(cols[7]), parse_attach(cols[8]), parse_attach(cols[9])
            rm, ps = direct_color_and_check_graph(n, p, q, int_edges, left_att, right_att, wires)
            assert rm == rel_mask and ps == part
            rows = state_to_rows(p, q, rel_mask)
            rec = (ra_id, n, p, q, rel_mask, part, wires, rows)
            atoms.append(rec)
            atoms_by_r[p].append(rec)
    print(f"[PASS 1/4] All {len(atoms)} right-S_q-canonical atoms verified edge-by-edge ({time.time()-t0:.2f}s).")

    t1 = time.time()
    states = {}
    key_to_dist = {}
    with open(CERT_DIR / "states.tsv") as f:
        f.readline()
        for line in f:
            cols = line.rstrip("\n").split("\t")
            sid, p, q = int(cols[0]), int(cols[1]), int(cols[2])
            rel_mask, part, wires = int(cols[3], 16), cols[4], parse_wires(cols[5])
            d, prev_s, prev_ra = int(cols[6]), int(cols[7]), int(cols[8])
            key = (p, q, rel_mask, part, wires)
            states[sid] = (key, d, prev_s, prev_ra)
            key_to_dist[canonicalize_LR(*key)] = d

    for sid, (key, d, _, _) in states.items():
        cur, seen, tot_n = sid, set(), 0
        while cur != -1:
            assert cur not in seen
            seen.add(cur)
            _, _, ps, pra = states[cur]
            tot_n += atoms[pra][1]
            cur = ps
        assert tot_n == d
    print(f"[PASS 2/4] All {len(states)} canonical witness chains acyclic with exact vertex counts ({time.time()-t1:.2f}s).")

    t2 = time.time()
    checked_w = 0
    with open(CERT_DIR / "key_witnesses.tsv") as f:
        f.readline()
        for line in f:
            cols = line.rstrip("\n").split("\t")
            tag, sid, p, q, d = cols[0], int(cols[1]), int(cols[2]), int(cols[3]), int(cols[4])
            rel_mask, part, wires = int(cols[5], 16), cols[6], parse_wires(cols[7])
            int_edges, left_att, right_att = parse_edges(cols[9]), parse_attach(cols[10]), parse_attach(cols[11])
            assert len(wires) == 0
            rm, ps = direct_color_and_check_graph(d, p, q, int_edges, left_att, right_att, wires)
            assert rm == rel_mask and ps == part
            checked_w += 1
    print(f"[PASS 3/4] All {checked_w} key witnesses (all K=22 & all (p,q) maxima) verified edge-by-edge ({time.time()-t2:.2f}s).")

    # 4. Full independent closure & triangle inequality audit on all 336,523 canonical transitions
    t3 = time.time()
    for ra_id, n, p, q, rel_mask, part, wires, _ in atoms:
        ckey = canonicalize_LR(p, q, rel_mask, part, wires)
        assert ckey in key_to_dist and key_to_dist[ckey] <= n, f"Seed violation for ra {ra_id}"
    total_tr, valid_tr = 0, 0
    for sid, (key, d, _, _) in states.items():
        p, r, relA, partA, wiresA = key
        rowsA = state_to_rows(p, r, relA)
        for ra_id, nB, _, q, relB, partB, wiresB, rowsB in atoms_by_r[r]:
            total_tr += 1
            res = compose_py(p, r, q, rowsA, partA, wiresA, rowsB, partB, wiresB)
            if res is None:
                continue
            valid_tr += 1
            ckey = canonicalize_LR(*res)
            assert ckey in key_to_dist, f"Closure failure at state {sid} x ra {ra_id}"
            assert key_to_dist[ckey] <= d + nB, f"Triangle inequality failure at state {sid} x ra {ra_id}"
    print(f"[PASS 4/4] Independent Python closure & triangle inequality VERIFIED: {valid_tr} valid / {total_tr} total transitions, 0 violations ({time.time()-t3:.2f}s).")

if __name__ == "__main__":
    main()
