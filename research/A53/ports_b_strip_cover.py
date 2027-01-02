"""Read the returned state list, verify a small cover for use in P0.
No shortest paths or enumeration of chains. Run with assertions enabled.
Only the premise that the zip covers all possible terminal records is external.
"""
import csv
import io
from itertools import permutations
from zipfile import ZipFile
from collections import Counter
from ports_gadgets import Pole, base, bits, rel

# State numbers are just pointers to the 34 chosen graphs, not a minimality claim.
IDS = (361,362,48,57,87,86,145,121,147,151,284,405,271,275,278,279,286,
       334,567,274,771,522,611,736,511,525,557,562,573,612,766,1054,765,1302)

def read_rows(z, name, key):
    raw = z.read('ports_b_strip/'+name+'.tsv')
    return {int(r[key]):r for r in csv.DictReader(io.StringIO(raw.decode()),delimiter='\t')}

def reorder(a, idx):
    return list(list(permutations(a))[int(idx)])

def build(i, states, atoms):
    # Each wire becomes a reference to the incoming endpoint of that wire.
    chain = []
    while i >= 0:
        assert i not in chain
        chain.append(i)
        i = int(states[i]['prev_state'])
    left, right, edges, n = [], [], [], 0
    for i in reversed(chain):
        r = states[i]
        a = atoms[int(r['prev_ra'])]
        if a['int_edges'] != '-':
            for pair in a['int_edges'].split(';'):
                u, v = map(int,pair.split('-'))
                edges.append([n+u,n+v])
        def attach(side):
            return [] if a[side]=='-' else [n+int(k) if int(k)>=0 else None
                                             for k in a[side].split(',')]
        x, y = attach('left_attach'), attach('right_attach')
        wire = {}
        if a['wires']!='-':
            for w in a['wires'].split(','):
                u,v = w.split('-')
                wire[int(u[1:])] = int(v[1:])
        assert set(wire) == {j for j,k in enumerate(x) if k is None}
        assert set(wire.values()) == {j for j,k in enumerate(y) if k is None}
        if i==chain[-1]:
            left = x
            for j,h in wire.items():
                left[j] = y[h] = -j-1
        else:
            assert len(right)==len(x)
            for j,u in enumerate(right):
                if j in wire:
                    y[wire[j]] = u
                elif u<0:
                    left[left.index(u)] = x[j]
                else:
                    edges.append([u,x[j]])
        n += int(a['n'])
        left = reorder(left, r['prev_il'])
        right = reorder(y, r['prev_ir'])
    assert 0<n<=14 and len(left)==len(right)==3 and min(left+right)>=0
    seen = {0}
    for _ in range(n):
        for u,v in edges:
            if u in seen or v in seen:
                seen.update((u,v))
    assert len(seen)==n
    return [n,edges,left+right]

def main():
    if not __debug__:
        raise RuntimeError('Use Python without -O')
    with ZipFile(base/'PORTS_B_STRIP_REPLAY.zip') as z:
        states = read_rows(z,'states','state_id')
        atoms = read_rows(z,'rcanon_atoms','ra_id')
    p = Pole(6)
    masks = set()
    sizes = Counter()
    for i in IDS:
        g = build(i,states,atoms)
        m = rel(p,g)  # existing local solver checks all 31 named representatives
        assert m == int(states[i]['rel_mask_hex'],16)
        sizes[g[0]] += 1
        masks.update(p.act(m,perm) for perm in p.sym)
    print('verified graph sizes:',sorted(sizes.items()),'permuted relations:',len(masks))
    # All internal components meeting the boundary makes 000000 connected.
    targets = {i:int(r['rel_mask_hex'],16) for i,r in states.items()
               if r['p']==r['q']=='3' and r['is_final']=='1' and r['part']=='000000'}
    assert len(targets)==3439
    ordered = sorted(masks,key=int.bit_count)
    exceptional = []
    for i,m in targets.items():
        assert 0<m<(1<<31)
        todo = m
        for a in ordered:
            if a & m == a:
                todo &= ~a
                if not todo:
                    break
        if todo:
            exceptional.append((i,m,todo))
    print('targets:',len(targets),'exceptional (id, I, uncovered):',exceptional)
    assert exceptional == [(2015,65794029,1)] and p.words[0]==(0,)*6
    m = targets[2015]
    idx = [p.index(tuple(int(k in (0,j)) for k in range(6))) for j in range(1,6)]
    print('minority pairs through port 0, word indices:',idx)
    assert all((m>>k)&1 for k in idx)
    print('PASS: all listed connected six-port targets covered, allowing the exterior flip in 2015.')

if __name__ == '__main__':
    main()
