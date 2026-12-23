"""Integer-only certificate for the independence polytope in the note.
Run with Python 3.9+ (standard library). No input data or root finder.
"""
from math import comb


def check(condition):
    if not condition:
        raise ArithmeticError("certificate failed")


def violations(q, p, n):
    """Number with sum <= 2q and sum in the given p-block > q."""
    # r is the total left for the other coordinates and the slack.
    # At r=0 the entire sum 2q is in the given block.
    term = comb(2*q + p - 1, p - 1)
    total = 0
    for r in range(q):
        total += term
        term, rem = divmod(term * (2*q-r) * (r+n-p+1),
                           (2*q-r+p-1) * (r+1))
        check(rem == 0)
    return total


def direct(parts, d):
    """Ehrhart counts by stars and bars, then series multiplication."""
    n = sum(parts)
    counts = [comb(2*q+n, n) - sum(violations(q, p, n) for p in parts)
              for q in range(d+1)]
    diff = [(-1)**i * comb(n+1, i) for i in range(d+1)]
    return [sum(diff[i] * counts[j-i] for i in range(j+1))
            for j in range(d+1)]


def via_base(parts, d):
    """Second derivation using Fu (2.1), with one singleton and +t.
    Accumulate the same binomial products only once for each j and k.
    """
    m = sum(parts) + 1
    out = [1]
    for j in range(1, d+1):
        v = comb(m, 2*j)
        for p in parts:
            if p < j:
                continue
            term = comb(m-j-1, j-1)
            for k in range(j, p+1):
                v -= term
                if k < p:
                    term, rem = divmod(term * (k+1) * (m-k-j),
                                       (k+1-j) * (m-k-1))
                    check(rem == 0)
        out.append(v)
    return out


def certificate(h, x):
    # Q(x) = sum_{i=0}^d h_i (-x)^(d-i) d^(2i) / (h_d d^(2d)).
    d = len(h)-1
    a = b = c = 0
    scale = 1
    for coeff in h:
        a, b, c = coeff*scale - x*a, -a - x*b, -2*b - x*c
        scale *= d*d
    den = h[-1] * d**(2*d)
    check(den > 0 and b*b < a*c)
    return [v*10**21 // den for v in (a,b,c)]


if __name__ == "__main__":
    parts = (6, 994, 1067)
    d = sum(parts) - max(parts)
    h = direct(parts, d)
    check(h == via_base(parts, d))
    check(h[-1] == comb(1068, 68))
    print(f"Both counts agree on all {d+1} coefficients.")
    floors = certificate(h, 1663)
    print("Floors of 10^21 times (Q, Q', Q'') at 1663:", floors)
    check(floors == [-30339, -2792, -340])
    print("PASS: Q'^2 - Q Q'' < 0 by exact integer arithmetic.")
