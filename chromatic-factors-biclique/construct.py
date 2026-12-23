"""Biclique construction for monic f, constant term first. Only exact arithmetic."""
from fractions import Fraction as Q
from math import factorial, lcm
from functools import cache
import json, sys


def solve(cols, y):
    a = [list(map(Q, row)) + [Q(b)] for row, b in zip(zip(*cols), y)]
    for i in range(len(a)):
        k = next(j for j in range(i,len(a)) if a[j][i])
        a[k],a[i] = a[i],a[k]
        a[i] = [v/a[i][i] for v in a[i]]
        for j in range(len(a)):
            if j != i and a[j][i]:
                a[j] = [x-a[j][i]*v for x,v in zip(a[j],a[i])]
    return [row[-1] for row in a]


def ordinary_target(f):
    # Coefficients of f in the falling factorial basis
    p = [1]
    for c in reversed(f[:-1]):
        p = [c]+[p[i-1]+(i*p[i] if i<len(p) else 0) for i in range(1,len(p)+1)]
    return p


def blocks(mask):
    s = mask
    while s:
        if s & -mask:
            yield s
        s = (s-1)&mask


def expansion(d, h):
    # Coefficients of X^i t^j for the partition polynomial in the proof.
    @cache
    def rec(mask):
        if not mask:
            return {(0,0):Q(1)}
        out = {}
        for b in blocks(mask):
            k = b.bit_count()
            mu = (-1)**(k-1)*factorial(k-1)
            terms = [(0,j,mu*v) for j,v in enumerate(h[b]) if v]
            if k==1:
                terms.append((1,0,1))
            if not terms:
                continue
            for (i,j),a in rec(mask^b).items():
                for u,v,w in terms:
                    key = (i+u,j+v)
                    out[key] = out.get(key,0)+a*w
        return {ij:v for ij,v in out.items() if v}
    return rec((1<<d)-1)


def integer_seed(d, target):
    h = [[Q(0)]*3 for _ in range(1<<d)]
    h[2][0] = 1
    for j in range(1,d-1):
        h[3<<j][0] = -1
    h[1][0] = target[-2]-1
    free = [1 | (1<<i) for i in range(1,d)]
    tune(d,h,free,0,0,target)
    assert all(Q(row[0]).denominator == 1 for row in h)
    return h


def tune(d,h,free,power,loss,target=None):
    def residual():
        p = expansion(d,h)
        return [p.get((i,d-i-loss if target is None else 0),0)
                - (0 if target is None else target[i]) for i in range(len(free))]
    base = residual()
    cols = []
    for b in free:
        h[b][power] += 1
        cols.append([x-y for x,y in zip(residual(),base)])
        h[b][power] -= 1
    sol = solve(cols,[-v for v in base])
    for b,v in zip(free,sol):
        h[b][power] += v
    assert not any(residual())


def hermite(d,x):
    a,b = Q(1),x
    for i in range(1,d):
        a,b = b,x*b-i*a
    return b


def approximations(d):
    # Locate all positive roots by a refining rational grid, then bisect.
    k = 1
    while True:
        intervals = []
        left = Q(0)
        hleft = hermite(d,left)
        for j in range(1,(d+1)*k+1):
            right = Q(j,k)
            hr = hermite(d,right)
            if hr == 0:
                intervals.append((right,right))
            elif hr*hleft < 0:
                intervals.append((left,right))
            left,hleft = right,hr
        if len(intervals)==d//2:
            break
        k *= 2
    while True:
        a = [(l+r)/2 for l,r in intervals]
        yield [-x for x in reversed(a)] + ([Q(0)] if d%2 else []) + a
        for i,(l,r) in enumerate(intervals):
            m = (l+r)/2
            hm = hermite(d,m)
            intervals[i] = (m,m) if not hm else ((l,m) if hermite(d,l)*hm<0 else (m,r))


def invert(d,h,power):
    # h[0] is the shift N=2t^2. Invert the subset sums on complements.
    full = (1<<d)-1
    z = [h[full^b][power] for b in range(full+1)]
    for i in range(d):
        for b in range(1,full+1):
            if (b>>i)&1:
                z[b] -= z[b^(1<<i)]
    return z[1:]


def build(f):
    d = len(f)-1
    if d<1 or f[-1]!=1:
        raise ValueError('Expected a nonconstant monic polynomial')
    if d==1:
        n = max(1,f[0]+1)
        return dict(f=f,N=n,counts=[n-f[0]])
    target = ordinary_target(f)
    seed = integer_seed(d,target)
    for roots in approximations(d):
        h = [row[:] for row in seed]
        h[0][2] = 2
        for b in range(1,1<<d):
            k = b.bit_count()
            h[b][2] = Q(4,2**k)-2
        for i,r in enumerate(roots):
            h[1<<i][1] = -r
        try:
            tune(d,h,[1|(1<<i) for i in range(1,d)],2,0)
            if min(invert(d,h,2)) <= 0:
                continue
            for s in range(1,d):
                tune(d,h,[((1<<s)-1)|(1<<i) for i in range(s,d)],1,s)
        except StopIteration:
            continue
        break
    assert expansion(d,h) == {(i,0):v for i,v in enumerate(target) if v}
    rows = list(zip(*(invert(d,h,j) for j in range(3))))
    step = lcm(*(Q(a).denominator for row in rows for a in row))
    t = step
    while min(c+b*t+a*t*t for c,b,a in rows) <= 0:
        t *= 2
    counts = [c+b*t+a*t*t for c,b,a in rows]
    assert all(v.denominator==1 for v in counts)
    return dict(f=f,N=2*t*t,counts=list(map(int,counts)))


if __name__ == '__main__':
    print(json.dumps(build([int(i) for i in sys.argv[1:]])))
