"""Check 1 (brute force, exact).

For every n <= NMAX, enumerate all Dyck paths of semilength n and compare
    S_n(al, be) = sum_P prod_{peaks p} (al*x_p + be*y_p)/y_p
with the coefficient f_n(al, be) given by the Riccati recurrence
    f_0 = 1,  f_{n+1} = (2*al*n + al + be - 1) f_n + sum_{i=0}^n f_i f_{n-i}.

Both sides are polynomials in (al, be) of total degree <= n (a path has at most n peaks
and every peak factor is linear), so agreement on the unisolvent grid {i, j >= 0, i+j <= n}
proves S_n = f_n as polynomials, i.e. for all parameter values, for each n <= NMAX.
The special case al = 1, be = k is Bala's conjecture (OEIS A258219).
"""
import sys
import time
from fractions import Fraction as Fr
from common import dyck_peak_lists, riccati_sequence, simplex_grid

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 10

t0 = time.time()
ok = True
for n in range(0, NMAX + 1):
    paths = dyck_peak_lists(n)
    grid = simplex_grid(n)
    for (al, be) in grid:
        s = Fr(0)
        for pk in paths:
            w = Fr(1)
            for (x, y) in pk:
                w *= Fr(al * x + be * y, y)
            s += w
        if s != riccati_sequence(al, be, n)[n]:
            ok = False
            print(f"MISMATCH at n={n}, alpha={al}, beta={be}")
    print(f"n={n:2d}: {len(paths):6d} Dyck paths, identity checked at {len(grid):3d} grid points")
print("RESULT:", "S_n(alpha,beta) == f_n(alpha,beta) as polynomials for all n <= %d" % NMAX if ok else "FAILED",
      "(%.1f s)" % (time.time() - t0))
sys.exit(0 if ok else 1)
