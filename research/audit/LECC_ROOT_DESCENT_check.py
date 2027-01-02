"""Two small examples from sections 7 and 9. Pure Python, no file output."""
from itertools import combinations, product


def proper(assn):
    return all(not (set(e) & set(f)) or assn[e] != assn[f]
               for e, f in combinations(assn, 2))


def check_split():
    A = {1, 2, 3, 4}
    P, Q, R = A | {5}, {2, 3, 4, 5, 10}, {1, 6, 7, 8, 9}
    rows = (("q0", "14", "23"), ("q1", "02", "34"), ("q2", "13", "04"),
            ("01", "24"), ("03", "12"))
    order = "q0 q1 q2 01 02 03 04 12 13 14 23 24 34".split()
    assert set(order) == set(sum(rows, ()))
    L = {e: R if "3" in e else Q if e in {"01", "02", "04"} else P for e in order}
    assert proper({e: i for i, row in enumerate(rows) for e in row}
                  | {"pq": 3, "qp": 4})
    tau = dict(zip(order, (1, 2, 3, 3, 4, 8, 5, 5, 7, 1, 1, 2, 6), strict=True))
    assert proper(tau) and all(tau[e] in L[e] for e in L)
    assert len(A - {tau[e] for e in order if "q" in e}) < 2
    for v in "012":
        neighbors = [e for e in order if v in e and "q" not in e]
        assert len(neighbors) == 4
        for n in range(5):
            for ys in combinations(A, n):
                D = [e for e in neighbors if L[e].intersection(ys) and
                     (5 in L[e] or len(L[e].intersection(ys)) >= 2)]
                assert 1 + n <= len(D) + 2
    moved = {"s3" if e == "03" else e: L[e] - {1} if "q" in e else L[e] for e in L}
    moved["0q"] = P - {1}
    assert all(moved["s3"].isdisjoint(moved[e]) for e in moved if "0" in e)
    assert proper({e: i for i, row in enumerate(rows[:4] + (("s3", "12", "0q"),))
                   for e in row})
    sigma = dict(zip(order, (2, 3, 4, 10, 3, 8, 4, 5, 7, 1, 1, 2, 6), strict=True))
    sigma["s3"] = sigma.pop("03")
    sigma["0q"] = 5
    assert proper(sigma) and all(sigma[e] in moved[e] for e in moved)
    sigma["q0"] = sigma.pop("0q")
    sigma["03"] = sigma.pop("s3")
    assert proper(sigma | {"pq": 1, "qp": 2}) and all(sigma[e] in L[e] for e in L)
    print("split: (2a), ordinary rows, blocked and repaired assignments passed")


def reps(lists):
    return [t for t in product(*lists) if len(set(t)) == len(t)]


def check_joint():
    A = [{1, 2, 3}, {2, 3, 4}, {3, 4, 5}]
    L = [[{1, 6, 7, 8}, {2, 3, 9, 10}, {1, 6, 7, 8}],
         [{3, 4, 6, 7}] * 3, [{3, 4, 5, 6}] * 3]
    rows = {"p" + i: j for j, i in enumerate("uvw", 1)}
    rows.update({i + j: r for i, nums in zip("uvw", ((4, 3, 2), (3, 1, 4), (2, 4, 1)))
                 for j, r in zip("xyz", nums)})
    rows.update({"xX": 1, "yY": 2, "zZ": 3, "XY": 3, "YZ": 1, "XZ": 2})
    assert proper(rows)
    del rows["pu"], rows["pv"]
    rows["px"] = rows.pop("ux")
    rows["pz"] = rows.pop("uz")
    assert proper(rows)
    assert all((L[0][j] - {1}).isdisjoint(L[0][1]) for j in (0, 2))
    assert {1, 2}.isdisjoint(A[2]) and 1 not in L[0][1] and all(2 not in t for t in L[1])
    bad = [grid for grid in product(*map(reps, L))
           if all(len(set(column)) == 3 for column in zip(*grid))
           and not reps([a - set(row) for a, row in zip(A, grid)])]
    minima = []
    for i in range(3):
        counts = [sum(all(banned != got for banned, got in zip(t, g[i])) for g in bad)
                  for t in product(*L[i])]
        assert len(counts) == 64
        minima.append(min(counts))
    assert (len(bad), minima) == (3874, [844, 794, 52])
    print("joint: local bad records", len(bad), "minimum survivors", minima)


if __name__ == "__main__":
    check_split()
    check_joint()
