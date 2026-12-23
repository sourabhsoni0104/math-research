"""Shared helpers for the verification scripts (exact rational arithmetic only).

Conventions (same as OEIS A258219):
  * A Dyck path of semilength n is a lattice path from (0,0) to (2n,0) with steps
    U=(1,1) and D=(1,-1) that never goes below the x-axis.
  * A peak is a lattice point visited between two consecutive steps U D.
  * For parameters (al, be) the weight of a path is the product over its peaks
    p=(x_p, y_p) of (al*x_p + be*y_p)/y_p.  Bala's conjecture is al=1, be=k.
"""
from fractions import Fraction as Fr


def dyck_peak_lists(n):
    """Return the list of peak-coordinate tuples of all Dyck paths of semilength n."""
    out = []
    peaks = []

    def rec(x, h, ups, last_up):
        if x == 2 * n:
            out.append(tuple(peaks))
            return
        if ups < n:
            rec(x + 1, h + 1, ups + 1, True)
        if h > 0:
            if last_up:
                peaks.append((x, h))
            rec(x + 1, h - 1, ups, False)
            if last_up:
                peaks.pop()

    rec(0, 0, 0, False)
    return out


def dyck_words(n):
    """All Dyck words of semilength n as strings over {'U','D'}."""
    out = []

    def rec(w, ups, h):
        if len(w) == 2 * n:
            out.append(w)
            return
        if ups < n:
            rec(w + "U", ups + 1, h + 1)
        if h > 0:
            rec(w + "D", ups, h - 1)

    rec("", 0, 0)
    return out


def peak_weight_sum(n, al, be):
    """Brute force: sum over Dyck paths of semilength n of prod_p (al*x_p+be*y_p)/y_p."""
    al, be = Fr(al), Fr(be)
    total = Fr(0)
    for pk in dyck_peak_lists(n):
        w = Fr(1)
        for (x, y) in pk:
            w *= (al * x + be * y) / y
        total += w
    return total


def riccati_sequence(al, be, N):
    """Coefficients f_0..f_N of the unique power-series solution F of
         2*al*x^2*F' + 1 + ((al+be-1)*x - 1)*F + x*F^2 = 0,
       i.e. f_0 = 1, f_{n+1} = (2*al*n + al + be - 1) f_n + sum_{i=0}^n f_i f_{n-i}."""
    al, be = Fr(al), Fr(be)
    f = [Fr(1)]
    for n in range(N):
        f.append((2 * al * n + al + be - 1) * f[n] + sum(f[i] * f[n - i] for i in range(n + 1)))
    return f


def series_mul(a, b, N):
    """Product of two truncated power series (lists of coefficients) mod x^(N+1)."""
    out = [Fr(0)] * (N + 1)
    for i, ai in enumerate(a[: N + 1]):
        if ai == 0:
            continue
        for j, bj in enumerate(b[: N + 1 - i]):
            out[i + j] += ai * bj
    return out


def prefix_tables(al, be, D, HMAX):
    """Dynamic programme over prefixes (partial Dyck paths).

    alpha[d][h] = total weight of prefixes with d down-steps, final height h, last step U;
    beta[d][h]  = total weight of prefixes with d down-steps, final height h, last step D
                  (or the empty prefix, d=h=0).
    Only peaks already completed (an U immediately followed by D) contribute weights.
    Heights up to HMAX are tracked; all entries with d + h <= HMAX are exact
    (truncating the height only corrupts entries with d + h > HMAX).
    """
    al, be = Fr(al), Fr(be)
    A = [[Fr(0)] * (HMAX + 2) for _ in range(D + 1)]
    B = [[Fr(0)] * (HMAX + 2) for _ in range(D + 1)]
    B[0][0] = Fr(1)
    for d in range(D + 1):
        for h in range(1, HMAX + 2):            # append U
            A[d][h] = A[d][h - 1] + B[d][h - 1]
        if d < D:
            for h in range(0, HMAX + 1):        # append D; a new peak at (2d+h+1, h+1) if last step was U
                xp, yp = 2 * d + h + 1, h + 1
                B[d + 1][h] = B[d][h + 1] + (al * xp + be * yp) / yp * A[d][h + 1]
    return A, B


def simplex_grid(n):
    """Integer points (i,j) with i,j>=0, i+j<=n: a unisolvent set for bivariate
    polynomials of total degree <= n.  Two such polynomials that agree on this grid
    are identical."""
    return [(i, j) for i in range(n + 1) for j in range(n + 1 - i)]
