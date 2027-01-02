"""Small independent checks for p0_b9_all3, without rerunning the topology search.

Python 3.10+ with C++20 clang++ or g++ on PATH. Run without -O.
The comparison harness compiles only the two local propagation functions.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = HERE / 'p0_b9_all.cpp'
SHA = '645e3d83b2dfead1634c1890115a86e7be68282a082efcecd3e95b2af46f3d9c'


@lru_cache(None)
def blocks(i, j, k, w):
    """Distinguished labelled object and optional partners from the other rows."""
    if i == j == k == 0:
        return 1
    i, j, k = sorted((i, j, k), reverse=True)
    return sum(comb(j, s)*comb(k, t)*w**(s+t)*blocks(i-1, j-s, k-t, w)
               for s, t in product(range(min(1, j)+1), range(min(1, k)+1)))


def burnside(a, b, c):
    fixed = sum(comb(a, x)*comb(b, y)*comb(c, z)*blocks(x, y, z, 2)
                *blocks(2*(a-x), 2*(b-y), 2*(c-z), 1)
                for x, y, z in product(range(a+1), range(b+1), range(c+1)))
    quotient, residue = divmod(fixed, 2**(a+b+c))
    assert residue == 0
    return quotient


def audit_counts():
    rows = [s for s in (HERE/'P0_B9_PATTERNS.txt').read_text(encoding='utf-8-sig').splitlines()
            if '|' in s]
    log = (HERE/'p0_b9_all3.log').read_text(encoding='utf-8-sig').splitlines()
    shape = {s: tuple(len(row.split()) for row in s.split('|')) for s in rows}
    assert len(rows) == len(shape) == 1412
    assert Counter('b' in s for s in rows) == {False: 6, True: 1406}
    freq = Counter(shape.values())
    counts = {key: burnside(*key) for key in freq}
    assert len(counts) == 17
    assert sum(counts[key]*freq[key] for key in freq) == 229543867
    seen = set()
    totals = {}
    for line in log:
        if line.startswith('shape'):
            a, b, c, g, p = map(int, re.fullmatch(
                r'shape (\d)(\d)(\d) graphs (\d+) patterns (\d+)', line).groups())
            key = (a, b, c)
            assert key not in seen and (g, p) == (counts[key], freq[key])
            seen.add(key)
        else:
            stage, n, p = map(int, re.fullmatch(
                r'(\d+) topology=(\d+) patterns=(\d+)', line).groups())
            assert stage not in totals
            totals[stage] = n, p
    assert seen == set(counts)
    data = {}
    for line in (HERE/'p0_b9_all3.out').read_text(encoding='utf-8-sig').splitlines():
        row, *numbers = line.rsplit(maxsplit=10)
        assert row not in data and row in shape
        t = tuple(map(int, numbers))
        assert t[0] == counts[shape[row]] and t[0] >= t[1] >= t[2] >= t[3] >= t[4] >= t[5] >= 0
        assert bool(t[5]) == bool(t[9]) and t[9] >= t[6] >= t[7] == t[8] == 0
        if t[4]:
            assert 'b' not in row
        if t[6]:
            assert row == 'axz axz ayz | axy axz ayz | axy axz ayz'
        data[row] = t
    assert set(data) == set(rows)
    sums = {i: (sum(col), sum(map(bool, col))) for i, col in enumerate(zip(*data.values()))}
    assert sums == totals
    print('Burnside agrees for 17 shapes, 1412 rows, 229543867 labelled-row topologies.')
    print('Counts in execution order:', *(totals[i] for i in (0, 1, 2, 3, 4, 5, 9, 6, 7)))


def brute(lists, c, path):
    choices = [[bit for bit in (1, 2, 4, 8, 16) if bit & m] for m in lists]
    for seq in product(*choices):
        if any(u == v for u, v in zip(seq, seq[1:])):
            continue
        if not path:
            if seq[0] != seq[-1]:
                return True
            continue
        # c is the worst-case matched colour at both root vertices.
        u, v = {seq[0], c}, {seq[-1], c}
        if 1 not in u or 1 not in v or 2 not in u | v:
            return True
    return False


HARNESS = r"""
#include <algorithm>
#include <iostream>
#include <vector>
constexpr int X=1,Y=2;
using Word=std::vector<int>;
int n;
struct Plan{int c,S[12];};
// FUNCTIONS
int main(){
    int path; Plan t{};
    while(std::cin>>path>>t.c>>n){
        Word w;
        for(int i=0;i<n;++i){std::cin>>t.S[i];w.push_back(i);}
        if(path)w.push_back(n);
        if(path)std::rotate(w.begin(),w.begin()+n/2,w.end());
        std::cout<<feasible(t,w);
    }
}
"""


def audit_relations():
    compiler = shutil.which('clang++') or shutil.which('g++')
    if not compiler:
        raise RuntimeError('Put clang++ or g++ on PATH first')
    raw = SOURCE.read_bytes()
    assert sha256(raw).hexdigest() == SHA, 'Source changed, recheck the harness'
    cpp = raw.decode('utf-8')
    fns = cpp[cpp.index('int advance_set('):cpp.index('bool stopped(')]
    inputs, expected = [], []

    def case(path, c, actual, small):
        expected.append(str(int(brute(actual, c, path))))
        inputs.append(' '.join(map(str, [path, c, len(small), *small])))

    masks = [m for m in range(1, 32) if m.bit_count() <= 3]
    for c in (1, 2, 4):
        gap = 7 ^ c
        for m in masks:
            case(1, c, [m], [m])
        for a, b in product(masks, repeat=2):
            for length in range(7):
                path = length % 2
                # An alternating cycle has even length, a root-deleted path odd.
                short = (1 if path else 2) if length else 0
                case(path, c, [a]+[gap]*length+[b], [a]+[gap]*short+[b])
    with tempfile.TemporaryDirectory() as td:
        source, binary = Path(td)/'probe.cpp', Path(td)/'probe.exe'
        source.write_text(HARNESS.replace('// FUNCTIONS', fns), encoding='utf-8')
        subprocess.run([compiler, '-std=c++20', str(source), '-o', str(binary)], check=True)
        output = subprocess.run([str(binary)], input='\n'.join(inputs)+'\n', text=True,
                                capture_output=True, check=True).stdout
    assert len(output) == len(expected)
    for i, (actual, correct) in enumerate(zip(output, expected)):
        assert actual == correct, (inputs[i], actual, correct)
    print(f'Brute force vs C++ propagation and parity compression: {len(expected)} matches.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required. Run without -O.')
    audit_counts()
    audit_relations()
