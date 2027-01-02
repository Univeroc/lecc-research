"""Check the explicit construction from REPORT section 4."""
from itertools import product

for k in range(2, 9):
    A = range(k)
    slots = {}
    for i, j, t in product(A, repeat=3):
        c = 1 + (i + j + t) % k
        if (i == 0 and c == 1) or (j == 0 and i > 0 and c == 2):
            c = k + 1
        slots[i, j, c] = 1 if (i, j, t) == (1, 0, 0) else t
    assert len(slots) == k**3
    losses = {}
    for i, j in product(A, repeat=2):
        table = set(range(1, k+1))
        if i == 0 or j == 0:
            table.remove(1 if i == 0 else 2)
            table.add(k+1)
        nums = {slots[i, j, c] for c in table}
        if len(nums) != k:
            losses[i, j] = set(A) - nums
    assert losses == {(1, 0): {0}}
    for t, i, z in product(A, A, range(2)):
        colors = [c for (a, b, c), s in slots.items() if s == t and (a, b)[z] == i]
        assert len(set(colors)) == len(colors)
    print(k, losses)
