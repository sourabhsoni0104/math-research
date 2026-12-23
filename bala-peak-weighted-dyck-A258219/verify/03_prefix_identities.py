"""Check 3 (dynamic programming over prefixes, exact).

Let alpha_{d,h} (resp. beta_{d,h}) be the total weight of prefixes of Dyck paths
(nonnegative U/D words) with d down-steps and final height h whose last step is U
(resp. is D, or the prefix is empty).  The proof shows
    B(x,q) = sum beta_{d,h} x^d q^h = (1-q) F / (1 - q F),
    A(x,q) = sum alpha_{d,h} x^d q^h = q F / (1 - q F),
i.e.  alpha_{d,h} = [x^d] F^h  and  beta_{d,h} = [x^d] F^h (F - 1)  for h >= 1,
      beta_{d,0} = [x^d] F,
where F is the Riccati series.  This script checks these identities:
  * exactly as polynomials in (al,be) for d <= DGRID (unisolvent grid), and
  * at random rational parameter values for d <= DRAND.
"""
import random
import sys
from fractions import Fraction as Fr
from common import prefix_tables, riccati_sequence, series_mul, simplex_grid

DGRID, DRAND, HCHK = 12, 40, 10
random.seed(2026)


def check(al, be, D, H):
    HMAX = D + H + 2
    A, B = prefix_tables(al, be, D, HMAX)
    f = riccati_sequence(al, be, D)
    if any(B[n][0] != f[n] for n in range(D + 1)):
        return False
    Fm1 = [Fr(0)] + f[1:]
    Fh = [Fr(1)] + [Fr(0)] * D
    for h in range(1, H + 1):
        Fh = series_mul(Fh, f, D)                 # F^h
        FhFm1 = series_mul(Fh, Fm1, D)            # F^h (F-1)
        for d in range(D + 1):
            if A[d][h] != Fh[d] or B[d][h] != FhFm1[d]:
                return False
    return True


ok = True
# exact polynomial identities: every entry with d down-steps has total degree <= d in (al,be)
for (i, j) in simplex_grid(DGRID):
    ok &= check(i, j, DGRID, HCHK)
print(f"exact (polynomial) check, d <= {DGRID}, 1 <= h <= {HCHK}:", "OK" if ok else "FAIL")
pts = [(Fr(1), Fr(k)) for k in range(-3, 6)] + [
    (Fr(random.randint(-60, 60), random.randint(1, 25)), Fr(random.randint(-60, 60), random.randint(1, 25)))
    for _ in range(8)]
ok2 = all(check(a, b, DRAND, HCHK) for (a, b) in pts)
print(f"random-point check, d <= {DRAND}, 1 <= h <= {HCHK}, {len(pts)} parameter points:", "OK" if ok2 else "FAIL")
print("RESULT:", "prefix identities verified" if ok and ok2 else "FAILED")
sys.exit(0 if ok and ok2 else 1)
