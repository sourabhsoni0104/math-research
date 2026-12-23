"""Independent certificate check by counting matchings in the complement.
No polynomial lifting, set partitions, linear algebra or fractions are used.
"""
import json
import sys
from pathlib import Path


def falling(x,d):
    y = 1
    for i in range(d):
        y *= x-i
    return y


def check(cert):
    f,N,counts = (cert[key] for key in ('f','N','counts'))
    d = len(f)-1
    if not (d>=1 and all(type(a) is int for a in f) and f[-1]==1 and
            type(N) is int and N>=0 and len(counts)==2**d-1 and
            all(type(a) is int and a>=0 for a in counts)):
        raise ValueError('Malformed input')
    full = 2**d-1
    dp = [1]+[0]*full
    for forbidden,columns in enumerate(counts,1):
        # Add this class of interchangeable columns. Each newly matched
        # row must choose a distinct column in the class.
        ways = [falling(columns,j) for j in range(d+1)]
        new = dp[:]
        for used,v in enumerate(dp):
            if not v:
                continue
            avail = full & ~(used|forbidden)
            sub = avail
            while sub:
                new[used|sub] += v*ways[sub.bit_count()]
                sub = (sub-1)&avail
        dp = new
    matching = [0]*(d+1)
    for used,v in enumerate(dp):
        matching[used.bit_count()] += v
    k = sum(counts)
    # Both sides have degree at most d. At x=k+j the clique already
    # occupies k colors, with j fresh colors for unmatched rows.
    for j in range(d+1):
        left = sum(matching[i]*falling(j,d-i) for i in range(d+1))
        right = 0
        for c in f[::-1]:
            right = (k+j-N)*right+c
        if left!=right:
            raise ValueError(f'Identity failed at q=k+{j}')
    return d,k


if __name__=='__main__':
    for path in list(map(Path,sys.argv[1:])) or sorted(Path(__file__).parent.glob('examples/*.json')):
        d,k = check(json.loads(path.read_text()))
        print(f'PASS {path.name}  degree {d}  clique size {k if k<10**24 else str(len(str(k)))+" digits"}')
