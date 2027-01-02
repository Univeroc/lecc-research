"""Exhaustive pure-Python check of seven-vertex P1 shores, q=4, B=6."""
from itertools import combinations
import json
import time

N = 7
TARGET = (2, 2, 2, 3, 3, 3, 3)  # terminal vertices 0,1,2 have one spoke each
P1_FORBIDDEN = {"113", "121", "123", "212", "223", "311", "321", "322", "323"}


def connected(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    seen = {0}
    todo = [0]
    while todo:
        v = todo.pop()
        for w in adj[v]:
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return len(seen) == n


def shores():
    """All labeled loopless multigraphs with degree sequence TARGET."""
    pairs = list(combinations(range(N), 2))
    counts = [0] * len(pairs)
    out = []

    def rec(pos, rem):
        if pos == len(pairs):
            if not any(rem):
                edges = [pairs[i] for i, m in enumerate(counts) for _ in range(m)]
                if connected(N, edges):
                    out.append(edges)
            return
        a, b = pairs[pos]
        # Every edge multiplicity is bounded by both residual degrees.
        hi = min(rem[a], rem[b])
        # Prune vertices with no remaining available partner.
        for m in range(hi + 1):
            if m:
                rem[a] -= m
                rem[b] -= m
                counts[pos] = m
            else:
                counts[pos] = 0
            if min(rem) >= 0:
                possible = True
                for v, degree in enumerate(rem):
                    if degree == 0:
                        continue
                    if not any(v in p and min(rem[p[0]], rem[p[1]]) > 0
                               for p in pairs[pos + 1:]):
                        possible = False
                        break
                if possible:
                    rec(pos + 1, rem)
            if m:
                rem[a] += m
                rem[b] += m
        counts[pos] = 0

    rec(0, list(TARGET))
    return out


def proper_colorings(edges, n, q=3):
    used = [0] * n
    result = [-1] * len(edges)
    # First uncolored edge with the fewest available colors.
    def rec(left):
        if not left:
            yield tuple(result)
            return
        best_i = None
        best_mask = 0
        best_count = q + 1
        for i in left:
            a, b = edges[i]
            mask = ((1 << q) - 1) & ~(used[a] | used[b])
            count = mask.bit_count()
            if count == 0:
                return
            if count < best_count:
                best_i, best_mask, best_count = i, mask, count
                if count == 1:
                    break
        a, b = edges[best_i]
        nxt = [i for i in left if i != best_i]
        while best_mask:
            bit = best_mask & -best_mask
            best_mask -= bit
            used[a] |= bit
            used[b] |= bit
            result[best_i] = bit.bit_length() - 1
            yield from rec(nxt)
            used[a] ^= bit
            used[b] ^= bit
            result[best_i] = -1

    yield from rec(list(range(len(edges))))


def list_colorable(edges, n, lists):
    used = [0] * n
    assignment = [-1] * len(edges)
    all_ids = list(range(len(edges)))

    def rec(left):
        if not left:
            return True
        best_i = None
        best_mask = 0
        best_count = 5
        for i in left:
            a, b = edges[i]
            mask = lists[i] & ~(used[a] | used[b])
            count = mask.bit_count()
            if count == 0:
                return False
            if count < best_count:
                best_i, best_mask, best_count = i, mask, count
                if count == 1:
                    break
        a, b = edges[best_i]
        nxt = [i for i in left if i != best_i]
        while best_mask:
            bit = best_mask & -best_mask
            best_mask -= bit
            used[a] |= bit
            used[b] |= bit
            assignment[best_i] = bit.bit_length() - 1
            if rec(nxt):
                return True
            used[a] ^= bit
            used[b] ^= bit
            assignment[best_i] = -1
        return False

    return rec(all_ids)


def one_graph(W):
    # Each W edge occurrence has its own ID. Add the three spokes and triangle.
    edges = list(W)
    shore_count = len(edges)
    spoke_ids = []
    for i in range(3):
        spoke_ids.append(len(edges))
        edges.append((i, 7 + i))
    tri_ids = []
    for a, b in ((7, 8), (8, 9), (9, 7)):
        tri_ids.append(len(edges))
        edges.append((a, b))
    return edges, shore_count, spoke_ids, tri_ids


def candidate_lists(edges, shore_count, spoke_ids, tri_ids, coloring):
    # Identify the two shore edges in the Tait matching of each spoke.
    shore_by_color = {c: [] for c in range(3)}
    spoke_color_to_index = {}
    for i, edge_id in enumerate(spoke_ids):
        c = coloring[edge_id]
        spoke_color_to_index[c] = i
    for eid in range(shore_count):
        c = coloring[eid]
        # A color class on the seven shore vertices has one terminal deficit.
        if c in spoke_color_to_index:
            shore_by_color[c].append(eid)
    if any(len(shore_by_color[c]) != 3 for c in range(3)):
        return []
    # Match names are by spoke endpoint: M1, M2, M3. Required missing-color
    # pairs are (1,2), (1,3), (1,2), represented by 0-based colors.
    required = ((0, 1), (0, 2), (0, 1))
    from itertools import permutations, product
    out = []
    match_patterns = [list(permutations((a, b, None))) for a, b in required]
    for orientations in product(*match_patterns):
        lists = [0] * len(edges)
        for eid in range(shore_count):
            # The no-missing-P edge has list exactly 123, so contributes no
            # external-color entry to B.
            lists[eid] = 0b0111
        # Correct P1 triangle lists in edge order: 12=124, 23=124, 31=134.
        lists[tri_ids[0]] = (1 << 0) | (1 << 1) | (1 << 3)
        lists[tri_ids[1]] = (1 << 0) | (1 << 1) | (1 << 3)
        lists[tri_ids[2]] = (1 << 0) | (1 << 2) | (1 << 3)
        for eid in spoke_ids:
            lists[eid] = 0b0111
        # For each spoke-matching, choose which of its two shore edges misses
        # each prescribed P color. The endpoint index identifies M_i.
        by_match = {0: [], 1: [], 2: []}
        for c, eids in shore_by_color.items():
            match_index = spoke_color_to_index[c]
            by_match[match_index] = eids
        for match_index, missing_pattern in enumerate(orientations):
            eids = by_match[match_index]
            if len(eids) != 3:
                break
            for eid, missing in zip(eids, missing_pattern):
                if missing is not None:
                    lists[eid] = 0b1111 ^ (1 << missing)
        else:
            out.append(lists)
    return out


def main():
    start = time.monotonic()
    Ws = shores()
    print("connected labeled shores", len(Ws), flush=True)
    checked_graphs = 0
    tait_count = 0
    list_instances = 0
    unique_list_instances = set()
    witness = None
    for wi, W in enumerate(Ws):
        edges, shore_count, spokes, tri = one_graph(W)
        # Full graph must be connected and have degree 3.
        if not connected(10, edges):
            continue
        checked_graphs += 1
        coloring = next(proper_colorings(edges, 10), None)
        if coloring is None:
            continue
        tait_count += 1
        # One representative Tait coloring per graph is insufficient because
        # different Tait partitions may induce different required patterns.
        seen_partitions = set()
        for coloring in proper_colorings(edges, 10):
            partition = tuple(tuple(i for i in range(shore_count)
                                    if coloring[i] == coloring[spokes[m]])
                              for m in range(3))
            if partition in seen_partitions:
                continue
            seen_partitions.add(partition)
            for lists in candidate_lists(edges, shore_count, spokes, tri, coloring):
                key = (tuple(edges), tuple(lists))
                if key in unique_list_instances:
                    continue
                unique_list_instances.add(key)
                list_instances += 1
                if not list_colorable(edges, 10, lists):
                    witness = {"W": W, "edges": edges, "lists": lists,
                               "partition": partition, "graph_index": wi}
                    print("FOUND_UNCOLORABLE", json.dumps(witness), flush=True)
                    return
        if wi % 1000 == 0:
            print("progress", wi, "instances", list_instances,
                  "seconds", round(time.monotonic()-start, 2), flush=True)
    print(json.dumps({"connected_shores": len(Ws), "connected_full_graphs": checked_graphs,
                      "class1_full_graphs": tait_count, "unique_list_instances": list_instances,
                      "result": "none uncolorable", "seconds": round(time.monotonic()-start, 3)}))


if __name__ == "__main__":
    main()
