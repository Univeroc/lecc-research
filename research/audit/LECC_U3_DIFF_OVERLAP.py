"""Reproducible construction from LECC_U3_DIFF_OVERLAP.md.
Python 3.11+, standard library.  All actual colors are nonnegative integers.
Tests use assertions.  Run without -O.
"""
from collections import Counter, deque
from random import Random


def incidence(kept, d, counts):
    """Edge-color the bipartite graph joining columns to symbols in d colors."""
    ports = {}
    by_vertex = {}
    palette = set(range(d))

    def endpoints(e):
        i, v = e
        return ((0, i), (1, v))

    def put(e, t):
        assert e not in ports
        ports[e] = t
        for u in endpoints(e):
            assert t not in by_vertex[u]
            by_vertex[u][t] = e

    for i, col in enumerate(kept):
        assert len(col) == d
        for v in sorted(col):
            edge = (i, v)
            x, y = endpoints(edge)
            missing_x = palette - by_vertex.setdefault(x, {}).keys()
            missing_y = palette - by_vertex.setdefault(y, {}).keys()
            if missing_x & missing_y:
                a = min(missing_x & missing_y)
            else:
                a, b = min(missing_x), min(missing_y)
                # Swap the alternating path through the column x.
                u, t, path = x, b, []
                while t in by_vertex[u]:
                    e = by_vertex[u][t]
                    path.append((e, t))
                    p, r = endpoints(e)
                    u = r if u == p else p
                    assert u != y and len(path) <= len(ports)
                    t = a + b - t
                for e, t in path:
                    del ports[e]
                    for w in endpoints(e):
                        del by_vertex[w][t]
                for e, t in path:
                    put(e, a + b - t)
                a = b
                counts["incidence_swaps"] += 1
            put(edge, a)
    table = {(row, i): val for (i, val), row in ports.items()}
    assert len(table) == len(ports) == len(kept) * d
    for row in palette:
        assert len({table[row, i] for i in range(len(kept))}) == len(kept)
    for i, col in enumerate(kept):
        assert {table[row, i] for row in palette} == col
    return table


def stable(label, edges):
    """Rows prefer smaller labels, columns prefer larger labels."""
    wish = {}
    for e in sorted(edges, key=lambda f: -label[f]):
        wish.setdefault(e[0], []).append(e)
    free = deque(sorted(wish))
    cols = {}
    while free:
        b = free.popleft()
        while wish[b]:
            e = wish[b].pop()
            i = e[1]
            old = cols.get(i)
            if old is None or label[e] > label[old]:
                if old is not None:
                    free.append(old[0])
                cols[i] = e
                break
    rows = {e[0]: e for e in cols.values()}
    assert len(rows) == len(cols)
    for e in set(edges) - set(cols.values()):
        b, i = e
        assert ((b in rows and label[rows[b]] < label[e])
                or (i in cols and label[cols[i]] > label[e]))
    return rows, cols


def avoid(q, label, lists, veto, selected, counts):
    """Construct Theorem 2, including the stated varying-list extension."""
    assert q >= 1 and len(set(selected)) == len(selected) == q - 1
    row_edge = {(b, s): (b, i) for (b, i), s in label.items()}
    col_edge = {(i, s): (b, i) for (b, i), s in label.items()}
    assert len(row_edge) == len(col_edge) == len(label)
    for e, s in label.items():
        assert 1 <= s <= q and len(lists[e]) == q
        for t, c in enumerate(selected, 1):
            w = row_edge.get((e[0], t))
            if t < s and c in lists[e] and w is not None:
                assert c in lists[w]
    for i, x in veto.items():
        g = selected.index(x) + 1 if x in selected else q
        assert (i, g) not in col_edge

    result, stages = {}, {}
    pending = set(label)
    for t, c in enumerate(selected, 1):
        active = {e for e in pending if label[e] <= t
                  and c in lists[e] and veto.get(e[1]) != c}
        rows, cols = stable(label, active)
        stages[t] = rows, cols
        for e in rows.values():
            pending.remove(e)
            result[e] = c
            counts["selected_edges"] += 1

    def preferred(e):
        b, i = e
        s = label[e]
        slots = {(0, t): row_edge.get((b, t)) for t in range(1, s)}
        slots.update({(1, t): col_edge.get((i, t)) for t in range(s + 1, q + 1)})
        assert len(slots) == q - 1
        return slots

    remaining = {}
    above = {}
    for e in sorted(pending):
        b, i = e
        s, original = label[e], lists[e]
        slots, charged = preferred(e), {}
        for t, c in enumerate(selected, 1):
            if c not in original:
                continue
            rows, cols = stages[t]
            if s <= t and veto.get(i) == c:
                slot, w, case = (1, t), None, "column_gap"
            elif s <= t:
                if b in rows and label[rows[b]] < s:
                    w, case = rows[b], "preferred_row"
                    slot = (0, label[w])
                else:
                    w, case = cols[i], "preferred_column"
                    slot = (1, label[w])
            elif b in rows:
                w, case = rows[b], "early_row"
                slot = (0, label[w])
            else:
                slot, w, case = (0, t), None, "row_gap"
            assert slots[slot] == w and slot not in charged
            assert w is None or result[w] == c
            charged[slot] = c
            counts[case] += 1
        if veto.get(i) in original and veto[i] not in selected:
            slot = (1, q)
            assert slots[slot] is None and slot not in charged
            charged[slot] = veto[i]
            counts["last_gap"] += 1
        above[e] = set(slots.values()) & pending
        remaining[e] = original - set(selected) - {veto.get(i)}
        assert len(charged) == len(set(charged.values()))
        assert set(charged.values()) == original - remaining[e]
        assert all(slots[w] not in pending for w in charged)
        assert len(above[e]) < len(remaining[e])
    while pending:
        color = min(remaining[min(pending)])
        active = {e for e in pending if color in remaining[e]}
        rows, _ = stable(label, active)
        assert rows
        for e in rows.values():
            result[e] = color
            pending.remove(e)
            counts["residual_edges"] += 1
        for e in pending:
            remaining[e].discard(color)
            assert len(above[e] & pending) < len(remaining[e])
    assert set(result) == set(label)
    assert all(c in lists[e] and c != veto.get(e[1]) for e, c in result.items())
    for axis in (0, 1):
        assert len({(e[axis], c) for e, c in result.items()}) == len(result)
    return result


def construct(U, C, x, counts=None):
    """Return a (row, column) -> actual color dictionary, given Theorem 1."""
    counts = Counter() if counts is None else counts
    k = len(C)
    assert k >= 2 and len(U) == k - 1 and len(x) == k
    assert all(len(u) + len(c) == k and not u & c for u in U for c in C)
    assert all(min(s, default=0) >= 0 for s in U + C)
    common = set.intersection(*C)
    P, E = [u | common for u in U], [c - common for c in C]
    q = len(P[0])
    veto = {i: a for i, a in enumerate(x) if a not in E[i]}
    names = sorted(set(veto.values()))
    assert len(names) >= q
    selected = names[:max(0, q - 1)]
    index = {c: t for t, c in enumerate(selected, 1)}
    kept = []
    for i, pool in enumerate(E):
        # Ordinary label t has virtual symbol -t.
        col = pool | set(range(-q, 0))
        if i not in veto:
            col.remove(x[i])
        elif q:
            col.remove(-index.get(x[i], q))
        else:
            col.remove(min(col))
        kept.append(col)
    tab = incidence(kept, k - 1, counts)
    label = {e: -a for e, a in tab.items() if a < 0}
    if q:
        lists = {e: P[e[0]] for e in label}
        tab.update(avoid(q, label, lists, veto, selected, counts))
    assert len(tab) == k * (k - 1)
    for (b, i), color in tab.items():
        assert color in U[b] | C[i] and color != x[i]
    for b in range(k - 1):
        assert len({tab[b, i] for i in range(k)}) == k
    for i in range(k):
        assert len({tab[b, i] for b in range(k - 1)}) == k - 1
    counts["boards"] += 1
    counts["board_cells"] += len(tab)
    counts["q_zero"] += int(q == 0)
    counts["q_full"] += int(q == k)
    counts["common_moved"] += int(bool(common))
    counts["repeat_veto"] += int(len(names) < len(veto))
    counts["overlapping_rows"] += int(any(
        u & v and u != v for b, u in enumerate(U) for v in U[:b]))
    return tab


def trial(k, h, rng, counts):
    a = rng.randint(0, k - h)
    q = h + a
    U = [set(rng.sample(range(h + 2), h)) for _ in range(k - 1)]
    common = set(range(100, 100 + a))
    size = k - q
    # First two rows of the incidence graph have disjoint real parts.
    E = [set(range(200, 200 + size)), set(range(200 + size, 200 + 2 * size))]
    E += [set(rng.sample(range(200, 201 + 2 * size), size)) for _ in range(k - 2)]
    C = [e | common for e in E]
    x = rng.sample(sorted(set.union(*U, common) | set(range(400, 400 + k))), q)
    for i in range(q, k):
        x.append(rng.choice(sorted(E[i])) if not x or rng.randrange(2)
                 else rng.choice(x + [500 + i]))
    order = list(range(k))
    rng.shuffle(order)
    return construct(U, [C[i] for i in order], [x[i] for i in order], counts)


def varied(q, rng, counts):
    # Subgraphs of a q-by-q Latin square.  Multiple gaps are allowed.
    label = {(b, i): 1 + (b + i) % q for b in range(q) for i in range(q)
             if rng.randrange(4) != 0}
    selected = list(range(1, q))
    veto = {}
    for i in range(q):
        gaps = sorted(set(range(1, q + 1)) -
                      {s for (b, j), s in label.items() if i == j})
        if gaps:
            t = rng.choice(gaps)
            veto[i] = t if t < q else q + rng.randrange(q)
    lists = {}
    for e, s in sorted(label.items(), key=lambda kv: kv[1]):
        b, i = e
        special = {t for t in selected if rng.randrange(2) and
                   (t >= s or t in lists.get((b, (t - 1 - b) % q), {t}))}
        lists[e] = special | set(rng.sample(range(q, 3 * q), q - len(special)))
    avoid(q, label, lists, veto, selected, counts)
    counts["varying_instances"] += 1


def main():
    assert __debug__
    seed = 20270101
    rng, counts = Random(seed), Counter()
    for k in range(2, 17):
        for h in range(k + 1):
            for _ in range(10):
                trial(k, h, rng, counts)
    for q in range(1, 15):
        for _ in range(48):
            varied(q, rng, counts)
    for case in ("row_gap", "column_gap", "early_row", "preferred_row",
                 "preferred_column", "last_gap", "overlapping_rows", "q_zero",
                 "q_full", "repeat_veto", "common_moved", "incidence_swaps"):
        assert counts[case] > 0
    print("seed", seed)
    for name, value in sorted(counts.items()):
        print(name, value)


if __name__ == "__main__":
    main()
