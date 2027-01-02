"""Exact finite audit of the P1 boundary set and Q-tests."""
from itertools import product

P = "123"
F = {"113", "121", "123", "212", "223", "311", "321", "322", "323"}
all_states = {"".join(t) for t in product(P, repeat=3)}
Q0 = {t for t in all_states if len(set(t)) == 3}
Q1 = {
    t for t in all_states
    if any(i != j and t[i] != x[i] and t[j] != x[j] and t[i] != t[j]
           for x in ["323"] for i in range(3) for j in range(3))
}
assert Q0 == {"123", "132", "213", "231", "312", "321"}
assert F & Q0 == {"123", "321"}
assert F & Q1 == {"212"}
# Tait matching M_i consists of spoke f_i and the opposite triangle edge.
spokes = {"f1": set("123"), "f2": set("123"), "f3": set("123")}
triangle = {"e23": set("124"), "e31": set("134"), "e12": set("124")}
matching_edges = {"M1": [spokes["f1"], triangle["e23"]],
                  "M2": [spokes["f2"], triangle["e31"]],
                  "M3": [spokes["f3"], triangle["e12"]]}
required = {
    "1": {"M1", "M2", "M3"},
    "2": {"M1", "M3"},
    "3": {"M2"},
}
already_missing = {
    c: {m for m, es in matching_edges.items() if any(c not in e for e in es)}
    for c in "123"
}
assert already_missing == {"1": set(), "2": {"M2"}, "3": {"M1", "M3"}}
assert {c: set(matching_edges)-already_missing[c] for c in "123"} == required
position_count = sum(len(ms) for ms in required.values())
assert position_count == 6
four_color_equality = {"M1": ["234", "134"],
                       "M2": ["234", "124"],
                       "M3": ["234", "134"]}
assert sum(3-len(set(e) & set("123")) for es in four_color_equality.values() for e in es) == 6
assert {m: {c for c in "123" if any(c not in e for e in es)} for m, es in four_color_equality.items()} == {
    "M1": {"1", "2"}, "M2": {"1", "3"}, "M3": {"1", "2"}}
print("Q0 =", sorted(Q0))
print("F intersect Q0 =", sorted(F & Q0))
print("F intersect Q1(323) =", sorted(F & Q1))
print("missing colors already inside the triangle matchings =", already_missing)
print("required shore missing-color positions =", position_count, "so B >=", position_count)
print("four-color B=6 list patterns =", four_color_equality)
