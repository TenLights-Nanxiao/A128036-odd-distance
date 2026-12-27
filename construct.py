"""Generate an optimal ternary code. This convenience tool is not trusted by Lean.
Python 3.10+; no dependencies. Examples: python construct.py 13; python construct.py --test
"""
from itertools import combinations
from collections import Counter
import argparse

# Rotate every complete consecutive k-block simultaneously, preserving the suffix.
# Record: block length, fixed rows, orbit representatives.
SEEDS = {
    6: (5, '000000', '011221 022112'),
    7: (3, '0000000', '0000121 0000212 0121110 0212220'),
    8: (7, '00000000 11111110 22222220', '00011121 00021112'),
    9: (9, '000000000', '000011212 001020122'),
    11: (5, '00000000000', '00011001120 00012200101 01122221110 02122201222'),
    12: (3, '000000000000', '000000001012 000001012202 000012110111 001012102012 '
         '022022020120 022120202112 022121210011 112012102012'),
    13: (13, '0000000000000', '0000012202112 0101121211222')
}
TETRA = '0000 0111 0222 1012 1120 1201 2021 2102 2210'.split()
SMALL = {0: [''], 1: list('012'), 2: ['00','10','20'],
         3: ['000','001','112','122'], 4: TETRA, 5: ['0'+s for s in TETRA]}

def rotate(s, k, shift):
    end = len(s) // k * k
    return ''.join(s[j+shift:j+k]+s[j:j+shift] for j in range(0,end,k)) + s[end:]

def orbit_seed(n):
    k, fixed, reps = SEEDS[n]
    return fixed.split() + [rotate(w,k,i) for w in reps.split() for i in range(k)]

def block():
    u = '000011212'
    v = rotate(u,9,4)
    assert v == '112120000' and all(a != b for a,b in zip(u,v))
    def norm(w):
        return ''.join('1' if x == a else '2' if x == b else '0'
                       for x,a,b in zip(w,u,v,strict=True))
    return sorted(norm(w) for w in orbit_seed(9) if w not in (u,v))

BLOCK = block()

def lift(c):
    if c[0][0] != '0':
        raise ValueError('the first row must start with 0')
    return [w+c[0][1:] for w in BLOCK] + [w[0]*9+w[1:] for w in c[1:]]

def code(n):
    if n < 0:
        raise ValueError('n must be nonnegative')
    if n < 6:
        return SMALL[n].copy()
    base = 6 + (n-6) % 8
    rows = lift(SMALL[base-8]) if base in (9,10) else orbit_seed(base)
    for _ in range((n-base)//8):
        rows = lift(rows)
    return rows

def size(n):
    if n in (3,5):
        return {3:4, 5:9}[n]
    return 2*n + (-1)**(n*(n-1)//2)

def distance(a,b):
    return sum(x != y for x,y in zip(a,b,strict=True))

def check(n, rows):
    if len(rows) != size(n) or len(set(rows)) != len(rows):
        raise ValueError('incorrect size or duplicate rows')
    if not all(len(w) == n and set(w) <= set('012') for w in rows):
        raise ValueError('invalid row')
    # One bit per symbol in each column. Each mismatch contributes two set bits.
    masks = [sum(1 << (3*j+int(c)) for j,c in enumerate(w)) for w in rows]
    hist = Counter((x^y).bit_count()//2 for x,y in combinations(masks,2))
    if any(d % 2 == 0 for d in hist):
        raise ValueError('even distance')
    return dict(sorted(hist.items()))

def self_test():
    for n in SEEDS:
        check(n,orbit_seed(n))
    assert len(BLOCK) == 17 and BLOCK[0][0] == '0'
    assert all(distance(a,b)%2 for a,b in combinations(BLOCK,2))
    assert all(distance(x,c*9)%2 == (c != '0') for x in BLOCK for c in '012')
    total = 0
    for n in range(129):
        C = code(n)
        hist = check(n,C)
        if n <= 30:
            assert hist == Counter(distance(x,y) for x,y in combinations(C,2))
        total += sum(hist.values())
    print('PASS: n = 0..128,',total,'pairs; all orbit seeds and the 17-row block checked.')

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int,nargs='?',default=13)
    parser.add_argument('--test',action='store_true')
    args = parser.parse_args()
    if args.test:
        self_test()
    else:
        rows = code(args.n)
        print('# n =',args.n,'size =',len(rows),'distances =',check(args.n,rows))
        print(*rows,sep='\n')
