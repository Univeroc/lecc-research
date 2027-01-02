from new import *
def mins(S):
    bag=[]
    for m in sorted(set(S),key=int.bit_count):
        if all(u&m!=u for u in bag):bag.append(m)
    return bag
