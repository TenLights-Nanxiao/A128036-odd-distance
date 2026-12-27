"""Verify numerical source data for Historical.lean using Python 3.10+.
By default this reads only the archived inputs in Historical.lean.
Use --online to check the three public sources or --source-dir DIR to check
a directory with A128036.seq, a128036.txt and a128036_1.txt.
The Lean theorems do not trust this script.
"""
from pathlib import Path
from hashlib import sha256
from itertools import combinations, product
from collections import Counter
from urllib.request import Request, urlopen
import argparse, re

SOURCES = [
 ("A128036.seq", "https://raw.githubusercontent.com/oeis/oeisdata/539e9c691cf8155b3c1aee211f57bd15f6acab75/seq/A128/A128036.seq",
  "1f92e6e01d54f3fff148e1cbb6eb4225a708fd7eea78e74c6b916e489af9477c"),
 ("a128036.txt", "https://oeis.org/A128036/a128036.txt",
  "1f687289d5054fcd54006ab383206e43460ed5c5a4c05d760401936fd8925866"),
 ("a128036_1.txt", "https://oeis.org/A128036/a128036_1.txt",
  "07015ad9cdf5dd88bd6d333a8b2987784a29e05fc249668de57ac587c8c0d08f")]
parser = argparse.ArgumentParser(description=__doc__)
g = parser.add_mutually_exclusive_group()
g.add_argument("--online", action="store_true")
g.add_argument("--source-dir", type=Path)
opts = parser.parse_args()
if not __debug__:
    raise RuntimeError("Run without -O")
lean = Path(__file__).with_name("Historical.lean").read_text("utf-8-sig")
def digits(n, x):
    assert 0 <= x < 3**n
    return "".join(str(x//3**i%3) for i in range(n))
def unpack(key,n):
    vals = re.search(rf"def {key} : Code := \[([\d,\s]+)\]\.map \(digits {n}\)",lean)[1]
    return [digits(n,int(x)) for x in vals.split(",")]
rows = {n:unpack(f"ex{n}",n) for n in [6,7,8,11,12]}
rows[9] = [digits(9,int(re.search(rf"def {key} := digits 9 (\d+)",lean)[1])) for key in "abc"] + unpack("other",9)
rows[10] = ["0"+w for w in rows[9]]
points = [(1,i,j) for i,j in product(range(3),repeat=2)] + [(0,1,j) for j in range(3)] + [(0,0,1)]
rows[13] = ["".join(str(sum(i*j for i,j in zip(a,p))%3) for p in points) for a in product(range(3),repeat=3)]
def dist(a,b): return sum(x != y for x,y in zip(a,b,strict=True))
def check(n,C):
    assert len(C)==2*n+(-1)**(n*(n-1)//2)
    assert all(len(x)==n and set(x)<=set("012") for x in C)
    hist=Counter(dist(a,b) for a,b in combinations(C,2))
    assert all(d%2==1 for d in hist)
    return dict(sorted(hist.items()))
if opts.online or opts.source_dir:
    def read(item):
        name,url,expected=item
        if opts.source_dir:
            b=(opts.source_dir/name).read_bytes()
        else:
            with urlopen(Request(url,headers={'User-Agent':'A128036-source-comparison/1.0'}),timeout=45) as r:
                b=r.read()
        h=sha256(b).hexdigest()
        print("SOURCE",name,h,"identical" if h==expected else "CHANGED - comparing entries")
        return b.decode("utf-8-sig").replace("\r\n","\n")
    seq,fa,mu=map(read,SOURCES)
    for n in [6,7,8]:
        line=next(l for l in seq.splitlines() if l.startswith(f"%e A128036 a({n})"))
        assert rows[n]==re.findall(rf"[012]{{{n}}}",line)
    orig=[''.join(re.findall('[012]',l)) for l in fa.splitlines() if l.startswith('[')]
    assert len(orig)==19
    first=[3,12,14]
    assert rows[9]==[orig[i] for i in first+[j for j in range(19) if j not in first]]
    for n in [11,12]:
        assert rows[n]==re.findall(rf'^[012]{{{n}}}$',mu,re.M)
    print("All finite examples match the source data.")
for n in range(6,14):
    print("n=",n,"size=",len(rows[n]),"distance counts=",check(n,rows[n]))
assert check(13,rows[13])=={9:351}
assert check(9,rows[9])[9]==4
a,b=rows[9][:2]
assert (a,b)==("000001012","121210201") and dist(a,b)==9
def norm(w):return ''.join("1" if x==y else "2" if x==z else "0" for x,y,z in zip(w,a,b,strict=True))
B=list(map(norm,rows[9][2:]))
assert len(B)==17
assert all(dist(w,c*9)%2==(c!='0') for w in B for c in '012')
assert all(dist(x,y)%2 for x,y in combinations(B,2))
def lift(C):
    x=C[0][0]
    D=[''.join('0' if d==x else x if d=='0' else d for d in w) for w in C]
    return [w+D[0][1:] for w in B]+[w[0]*9+w[1:] for w in D[1:]]
for n in range(14,62):
    rows[n]=lift(rows[n-8])
    check(n,rows[n])
print("Additional finite cross-check through n=61. The universal proof is in Lean.")
print("PASS")

