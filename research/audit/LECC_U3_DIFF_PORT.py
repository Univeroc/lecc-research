"""Two-port obstructions at ordinary unequal slots. Python 3.10+, no packages.

Run without flags for the entire bound. --cpp PATH selects the optional C++17
coefficient worker. Add --compare to recompute each support family required for the proof in Python.
"""

import argparse
from collections import Counter, defaultdict
from functools import cache, lru_cache
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path

PATTERNS = {"F": ((1, 0), (0, 2)), "C": ((1, 1), (0, 2)), "X": ((1, 2), (0, 3))}


def partitions(n, lo=1):
    if n == 0:
        yield ()
        return
    for x in range(lo, n + 1):
        for rest in partitions(n - x, x):
            yield (x,) + rest


def matchings(vs):
    if not vs:
        yield ()
        return
    a = vs[0]
    for j in range(1, len(vs)):
        for rest in matchings(vs[1:j] + vs[j + 1 :]):
            yield ((a, vs[j]),) + rest


def canonical(n, E, pins=()):
    # The multigraph adjacency counts are canonicalized by ordered
    # partition refinement and individualization of tied vertices.
    A = [[0] * n for i in range(n)]
    adj = [[] for _ in A]
    for i, j in E:
        A[i][j] += 1
        A[j][i] += 1
        adj[i].append(j)
        adj[j].append(i)
    start = tuple((i,) for i in pins) + ((tuple(i for i in range(n) if i not in pins)),)

    def visit(part):
        while len(part) < n:
            labels = {x: i for i, C in enumerate(part) for x in C}
            nex = []
            for C in part:
                groups = defaultdict(list)
                for v in C:
                    groups[tuple(sorted(labels[w] for w in adj[v]))].append(v)
                nex.extend(tuple(groups[x]) for x in sorted(groups))
            if len(nex) == len(part):
                break
            part = tuple(nex)
        if len(part) == n:
            order = [C[0] for C in part]
            return bytes(A[i][j] for i, j in combinations(order, 2))
        _, k = min((len(C), i) for i, C in enumerate(part) if len(C) > 1)
        C = part[k]
        return min(
            visit(part[:k] + ((x,), tuple(y for y in C if y != x)) + part[k + 1 :]) for x in C
        )

    return visit(tuple(c for c in start if c))


def cubic(n):
    # Two of the ordinary colours form vertex-disjoint even cycles.
    # A 2-cycle represents two parallel edges. The third is a matching.
    seen = set()
    for sizes in partitions(n // 2):
        C = []
        u = 0
        for s in sizes:
            C.extend((u + i, u + (i + 1) % (2 * s)) for i in range(2 * s))
            u += 2 * s
        for M in matchings(tuple(range(n))):
            E = tuple(C) + M
            reach = {0}
            while True:
                old = len(reach)
                for a, b in E:
                    if a in reach or b in reach:
                        reach.update((a, b))
                if len(reach) == old:
                    break
            if len(reach) != n:
                continue
            key = canonical(n, E)
            if key not in seen:
                seen.add(key)
                yield E


def rooted(n, G):
    # The first vertex in the canonical key is deleted. The chosen two
    # incidences are unordered, since all pattern types are closed under
    # transposition followed by a permutation of true colour names.
    seen = set()
    for x in range(n):
        ends = [b if a == x else a for a, b in G if x in (a, b)]
        for s, t in combinations(ends, 2):
            key = (
                s == t,
                canonical(n, G, (x, s))
                if s == t
                else min(canonical(n, G, (x, s, t)), canonical(n, G, (x, t, s))),
            )
            if key in seen:
                continue
            seen.add(key)
            pins = (0, 0) if s == t else (0, 1)
            order = ([s] if s == t else [s, t]) + [i for i in range(n) if i not in (s, t, x)]
            yield tuple((order.index(a), order.index(b)) for a, b in G if x not in (a, b)), pins


@cache
def terms(k):
    return [
        (p, (-1) ** sum(p[i] > p[j] for i, j in combinations(range(k), 2)))
        for p in permutations(range(k))
    ]


def allmatch(E, blocked=frozenset()):
    def rec(i, mask, used):
        if i == len(E):
            yield mask
            return
        yield from rec(i + 1, mask, used)
        a, b = E[i]
        if a not in used and b not in used:
            yield from rec(i + 1, mask | (1 << i), used | {a, b})

    return rec(0, 0, blocked)


@cache
def factors(row):
    # Compute inversion signs via Vandermonde numeric sign.
    out = []
    for p in permutations(range(len(row))):
        z = sum(a << (3 * i) for i, a in zip(row, p))
        sign = 1
        for a, b in combinations(p, 2):
            sign *= 1 if b > a else -1
        out.append((z, sign))
    return out


def witnesses(E, M, one, pins):
    # Remove the matching M and multiply the remaining star factors.
    # Three bits store each partial exponent, biased by 3 - U[i].
    # A legal digit is <= 3. Adding at most 2 can never carry to the
    # next digit. Its 4-bit is the exact overflow flag. After collecting
    # equal powers, digit 3 marks an edge at its upper bound U[i].
    m = len(E)
    active = [i for i in range(m) if not M >> i & 1]
    stars = [tuple(i for i in active if v in E[i]) for v in range(1 + max(map(max, E)))]
    rows = [r for r in stars if len(r) > 1]
    slack = {
        i: 3 - (2 - sum(v in E[i] for j, v in enumerate(pins) if not one >> j & 1)) for i in active
    }
    if sum(3 - x for x in slack.values()) < sum(len(r) * (len(r) - 1) // 2 for r in rows):
        return set()
    rows.sort(key=lambda r: sum(3 - slack[i] for i in r) - len(r) * (len(r) - 1) // 2)
    low = sum(1 << (3 * i) for i in active)
    forbid = 4 * low
    states = {sum(slack[i] << (3 * i) for i in active): 1}
    for r in rows:
        nxt = {}
        for base, w in states.items():
            if not w:
                continue
            for z, sg in factors(r):
                t = base + z
                if t & forbid:
                    continue
                nxt[t] = nxt.get(t, 0) + w * sg
        states = nxt
        if not states:
            return set()
    seen = {x & (x >> 1) & low for x, w in states.items() if w}
    return {sum(1 << i for i in active if y >> (3 * i) & 1) for y in seen}


def masks(E, one, pins):
    m = len(E)
    full = (1 << m) - 1
    allowed = set(range(1 << m))
    for M in allmatch(E, {v for i, v in enumerate(pins) if one >> i & 1}):
        if all((x & M) != M for x in allowed):
            continue
        B = witnesses(E, M, one, pins)
        for forbidden in B:
            avail = full ^ (M | forbidden)
            x = avail
            while True:
                allowed.discard(M | x)
                if not x:
                    break
                x = (x - 1) & avail
    return allowed


def family(E, pins):
    # An empty support for a completely absent colour must pass. If it
    # fails, we may short-circuit all four tests on sparse inputs.
    if witnesses(E, 0, 0, pins):
        return [set() for _ in range(4)]
    return [masks(E, x, pins) for x in range(4)]


def families(test, pattern):
    r = max(map(max, pattern)) + 1
    return [
        set.intersection(*(test[int(x == c) + 2 * int(y == c)] for x, y in pattern))
        for c in range(r + 1)
    ]


def leading(E, pins):
    # Exponents 1,0,2 at the two specified and third dangling slots.
    # Taking degree 2 at the third slot deletes the corresponding
    # Vandermonde factors. Sign is immaterial, only zero is tested.
    m = len(E)
    inc = [[i for i, e in enumerate(E) if v in e] for v in range(1 + max(map(max, E)))]
    for i, v in enumerate(pins):
        inc[v].append(m + i)
    (at,) = [j for j, L in enumerate(inc) if len(L) < 3]
    inc[at].append(m + 2)
    if not all(len(L) == 3 for L in inc):
        raise ArithmeticError("slot count")
    order = []
    touch = set(range(m, m + 3))
    todo = set(range(len(inc)))
    while todo:
        v = max(todo, key=lambda i: len(set(inc[i]) & touch))
        order.append(inc[v])
        touch.update(inc[v])
        todo.remove(v)

    def rec(pos):
        if pos == len(order):
            return 1
        row = order[pos]
        unfilled = [i for i in row if values[i] < 0]
        total = 0
        for power, sgn in terms(3):
            if any(values[i] >= 0 and x != values[i] for i, x in zip(row, power)):
                continue
            for i, x in zip(row, power):
                if i in unfilled:
                    values[i] = 2 - x
            total += sgn * rec(pos + 1)
            for i in unfilled:
                values[i] = -1
        return total

    values = [-1] * m + [1, 0, 2]
    return rec(0)


def taut(n, E):
    # A signed count of ordinary colourings up to global colour names.
    inc = [[i for i, e in enumerate(E) if v in e] for v in range(n)]
    used = [0] * n
    col = [-1] * len(E)
    for a, i in enumerate(inc[0]):
        col[i] = a
        for x in E[i]:
            used[x] |= 1 << a

    def visit(left):
        if not left:
            r = 1
            for i, j, _ in inc:
                x, y = col[i], col[j]
                if (y - x) % 3 != 1:
                    r = -r
            return r
        best = 4
        for i in left:
            a, b = E[i]
            mask = 7 & ~(used[a] | used[b])
            z = mask.bit_count()
            if z == 0:
                return 0
            if z < best:
                best, chosen, avail = z, i, mask
        a, b = E[chosen]
        out = 0
        while avail:
            bit = avail & -avail
            avail ^= bit
            col[chosen] = bit.bit_length() - 1
            used[a] |= bit
            used[b] |= bit
            out += visit(left - {chosen})
            used[a] ^= bit
            used[b] ^= bit
        return out

    return visit(set(range(len(E))) - set(inc[0]))


def shrink(E, pins):
    s, t = pins
    if s == t:
        return None
    nn = [[b if a == v else a for a, b in E if v in (a, b)] for v in pins]
    if any(len(L) == 2 and L[0] == L[1] for L in nn):
        return "double"
    if t in nn[0] and len(nn[0]) == len(nn[1]) == 2:
        return "direct"
    return None


def patterns(pins):
    if pins[0] == pins[1]:
        return {"C": ((0, 1),)}
    return dict(PATTERNS, R=((0, 1), (1, 0)), T=((0, 0), (0, 1), (1, 1)))


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def covers(E, test, pairs):
    allowed = families(test, pairs)
    extra = sorted(allowed.pop() - {0})
    if any(not S for S in allowed):
        return
    m = len(E)
    full = (1 << m) - 1
    hits = [sum(1 << k for k, S in enumerate(extra) if S >> i & 1) for i in range(m)]

    @lru_cache(None)
    def touching(S):
        if not S:
            return 0
        first = S & -S
        return hits[first.bit_length() - 1] | touching(S ^ first)

    def visit(sets, one, two, three, domain):
        # Each set bit in one, two, three is covered at least that often.
        if len(sets) < len(allowed):
            for S in allowed[len(sets)]:
                if S & three:
                    continue
                allowed_next = domain & touching(S) & ~touching(two & S)
                yield from visit(
                    sets + (S,), one | S, two | (one & S), three | (two & S), allowed_next
                )
            return
        if three == full:
            yield sets
            return
        if not domain:
            return
        # Branch on the first occurrence of some still needed edge.
        ix = min(bits(full ^ three), key=lambda i: (domain & hits[i]).bit_count())
        for k in bits(domain & hits[ix]):
            S = extra[k]
            allowed_next = domain & touching(S) & ~touching(two & S)
            yield from visit(sets + (S,), one | S, two | (one & S), three | (two & S), allowed_next)
            # Include the chosen mask in its own subtree to allow repeated
            # supports. Exclude it in later sibling subtrees.
            domain ^= 1 << k

    yield from visit((), 0, 0, 0, (1 << len(extra)) - 1)


def possible(E, sets, pair, pins):
    used = [0] * (1 + max(map(max, E)))
    for v, c in zip(pins, pair):
        used[v] |= 1 << c
    lists = [sum((1 << c) for c, S in enumerate(sets) if S >> i & 1) for i in range(len(E))]
    if any(x.bit_count() != 3 for x in lists):
        raise ArithmeticError("list size")
    if pins[0] == pins[1] and pair[0] == pair[1]:
        return False
    chosen = [None] * len(E)

    def rec(left):
        if not left:
            return True
        best = 4
        for i in left:
            a, b = E[i]
            mask = lists[i] & ~(used[a] | used[b])
            n = mask.bit_count()
            if n == 0:
                return False
            if n < best:
                best, idx, z = n, i, mask
        rest = left - {idx}
        a, b = E[idx]
        while z:
            bit = z & -z
            z ^= bit
            used[a] |= bit
            used[b] |= bit
            chosen[idx] = bit.bit_length() - 1
            if rec(rest):
                return True
            used[a] ^= bit
            used[b] ^= bit
        return False

    if not rec(set(range(len(E)))):
        return False
    # Check the recovered colouring again using the original edge array.
    at = [set() for _ in used]
    for v, c in zip(pins, pair):
        at[v].add(c)
    for i, (u, v) in enumerate(E):
        c = chosen[i]
        if not sets[c] >> i & 1 or c in at[u] or c in at[v]:
            raise ArithmeticError("invalid extension")
        at[u].add(c)
        at[v].add(c)
    return True


def families_cpp(path, todo):
    from subprocess import PIPE, Popen

    with Popen([path], stdin=PIPE, stdout=PIPE, text=True) as child:
        for n, h, k, E, pins in todo:
            child.stdin.write(
                " ".join(map(str, [len(E), *pins, *[v for e in E for v in e]])) + "\n"
            )
            child.stdin.flush()
            masks = []
            for _ in range(4):
                parts = list(map(int, child.stdout.readline().split()))
                if not parts or len(set(parts[1:])) != parts[0]:
                    raise ArithmeticError("invalid output")
                masks.append(set(parts[1:]))
            yield masks
    if child.returncode:
        raise ArithmeticError("coefficient worker failed")


def sparse(todo):
    stats = Counter()
    seen = set()
    out = []
    for n, h, k, E, pins in todo:
        if n != 12 or len(E) != 15:
            raise ArithmeticError("wrong mother size")
        for i, j in combinations(range(len(E)), 2):
            keep = [e for x, e in enumerate(E) if x not in (i, j)]
            deg = [sum(v in e for e in keep) + pins.count(v) for v in range(11)]
            if deg.count(0) > 1 or min(deg[v] for v in pins) < 2:
                continue
            if 1 in deg:
                continue
            if any(deg[a] + deg[b] < 5 for a, b in keep):
                continue
            # A double between degree two and degree three is also greedy.
            if any(
                deg[a] + deg[b] == 5 and sum(set(e) == {a, b} for e in keep) > 1 for a, b in keep
            ):
                continue
            visible = [v for v in range(11) if deg[v]]
            reach = {0}
            for _ in visible:
                for a, b in keep:
                    if a in reach or b in reach:
                        reach.update((a, b))
            if len(reach) != len(visible):
                continue
            m = len(visible)
            if m not in (10, 11):
                raise ArithmeticError("wrong internal order")
            stats[f"raw{m}"] += 1
            G = [(visible.index(a), visible.index(b)) for a, b in keep]
            marks = (0,) if pins[0] == pins[1] else (0, 1)
            key = m, len(marks), min(canonical(m, G, marks), canonical(m, G, marks[::-1]))
            if key in seen:
                continue
            seen.add(key)
            stats[f"unique{m}"] += 1
            out.append((m, h, k, G, pins))
    print("sparse", dict(stats), flush=True)
    return out


def tasks(n):
    counter = Counter()
    todo = []
    for h, G in enumerate(cubic(n)):
        counter["unrooted"] += 1
        signed = abs(taut(n, G))
        zero = None
        for k, (E, pins) in enumerate(rooted(n, G)):
            counter["same" if pins[0] == pins[1] else "diff"] += 1
            if not E:
                if n != 2:
                    raise ArithmeticError("empty graph")
                continue
            cur = leading(E, pins)
            if abs(cur) != signed:
                raise ArithmeticError("ordinary sign count")
            if zero is None:
                zero = cur == 0
                if zero:
                    counter["zero"] += 1
            if zero != (cur == 0):
                raise ArithmeticError("leading discrepancy")
            if cur == 0:
                counter["same0" if pins[0] == pins[1] else "diff0"] += 1
                todo.append((n, h, k, E, pins))
    print("catalog", n, dict(counter), flush=True)
    return todo


def verify_batch(todo, label, cpp, small, compare, detail):
    retained = []
    stats = Counter()
    for item in todo:
        _, _, _, E, pins = item
        # Apply the two structural reductions only after all smaller
        # orders were handled, and only to the small saturated graphs.
        tag = shrink(E, pins) if small else None
        if tag:
            stats[tag] += 1
        else:
            retained.append(item)
    if cpp:
        iterator = families_cpp(cpp, retained)
    else:
        iterator = (family(E, pins) for _, _, _, E, pins in retained)
    digest = sha256()
    for idx, B in enumerate(iterator):
        n, h, k, E, pins = retained[idx]
        stats["roots"] += 1
        if cpp and compare:
            if 0 not in B[0]:
                if not witnesses(E, 0, 0, pins):
                    raise ArithmeticError("initial monomial disagreement")
            elif family(E, pins) != B:
                raise ArithmeticError("support families disagree")
        if 0 not in B[0]:
            stats["initial"] += 1
            digest.update(b"initial\n")
            continue
        any_pattern = False
        for typ, pairs in patterns(pins).items():
            stats["tests"] += 1
            S = families(B, pairs)
            if all(S[:-1]):
                any_pattern = True
                if detail and not small:
                    print("remaining", n, h, k, E, pins, typ, S)
            count = 0
            for sets in covers(E, B, pairs):
                count += 1
                if not any(possible(E, sets, p, pins) for p in pairs):
                    raise ArithmeticError(("witness", E, pins, pairs, sets))
                digest.update((typ + str(sets) + "\n").encode("ascii"))
            if count and detail:
                print("extensions", n, h, k, E, pins, typ, count)
            stats["extended_" + typ] += count
        stats["target" if any_pattern else "no_target"] += 1
        for X in B:
            digest.update((str(sorted(X)) + "\n").encode("ascii"))
    if stats["roots"] != len(retained):
        raise ArithmeticError("truncated check")
    print("checked", label, dict(sorted(stats.items())), digest.hexdigest(), flush=True)
    return stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cpp", type=Path, help="optional compiled coefficient worker")
    parser.add_argument("--compare", action="store_true")
    parser.add_argument("--small-only", action="store_true")
    parser.add_argument("--detail", action="store_true")
    args = parser.parse_args()
    if args.compare and not args.cpp:
        parser.error("--compare requires --cpp")
    cpp = str(args.cpp.resolve()) if args.cpp else None
    for n in (2, 4, 6, 8, 10):
        todo = tasks(n)
        if n == 2:
            continue
        verify_batch(todo, "small-" + str(n), cpp, True, args.compare, args.detail)
    if not args.small_only:
        todo = sparse(tasks(12))
        for n in (10, 11):
            group = [t for t in todo if t[0] == n]
            verify_batch(group, "sparse-" + str(n), cpp, False, args.compare, args.detail)
    print("No obstruction in the checked range.")


if __name__ == "__main__":
    main()
