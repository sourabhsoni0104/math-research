"""Check 5 (appendix result): Bala's conjectural g.f. for Dyck paths with nondecreasing peaks.

OEIS A138155: T(n,k) = number of Dyck paths of semilength n whose peak heights are weakly
increasing (left to right) and whose last peak has height k.  Conjecture (P. Bala, 2017):
    sum_{n,k} T(n,k) t^k x^n = sum_{k>=1} (t x (1-x))^k / prod_{i=2}^{k+1} (1 - 2x + x^i).
Equivalently (since (1-x)/(1-2x+x^{i+1}) = 1/(1 - x - x^2 - ... - x^i)):
    T(n,k) = [x^{n-k}] prod_{i=1}^{k} 1/(1 - x - x^2 - ... - x^i).
The proof is a bijection with k-tuples (c_1,...,c_k) of compositions, c_i having parts <= i.
This script (1) brute-forces T(n,k), (2) expands Bala's series, (3) runs the bijection and its
inverse on every path, and (4) compares with the OEIS data of A138155 and A048285.
"""
import sys
from fractions import Fraction as Fr
from common import dyck_words, series_mul

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 14

A138155 = [1,1,1,1,2,1,1,4,3,1,1,7,8,4,1,1,12,19,13,5,1,1,20,42,37,19,6,1,1,33,89,97,62,26,7,1,
           1,54,183,240,184,95,34,8,1,1,88,368,570,511,312,137,43,9,1,1,143,728,1312,1351,951,491,
           189,53,10,1]                                                           # rows n=1..11
A048285 = [1,1,2,4,9,21,51,126,316,800,2040,5230,13464,34773,90035,233590,607011,1579438,4114014,
           10725109,27979704,73035818,190737623,498320800,1302341411,3404552915,8902154847,
           23281653957,60897957049,159312797657]                                  # offset 0


def runs(word):
    """Decompose a Dyck word into maximal runs: list of (ascent a_j, descent b_j)."""
    out, i = [], 0
    while i < len(word):
        a = 0
        while i < len(word) and word[i] == 'U':
            a += 1; i += 1
        b = 0
        while i < len(word) and word[i] == 'D':
            b += 1; i += 1
        out.append((a, b))
    return out


def peak_data(word):
    """Return [(p_j, b_j)]: peak heights and the lengths of the descents that follow them."""
    h, out = 0, []
    for a, b in runs(word):
        h += a
        out.append((h, b))
        h -= b
    return out


def to_compositions(word):
    """Bijection: nondecreasing-peak Dyck path -> (k, (c_1,...,c_k))."""
    pd = peak_data(word)
    k = pd[-1][0]
    comps = [[] for _ in range(k)]
    for (p, b) in pd[:-1]:
        comps[p - 1].append(b)
    return k, tuple(tuple(c) for c in comps)


def from_compositions(k, comps):
    """Inverse bijection: peaks at height i with descents c_i (in order), then a final peak of height k."""
    seq = [(i + 1, b) for i, c in enumerate(comps) for b in c] + [(k, k)]
    word, h = "", 0
    for (p, b) in seq:
        word += "U" * (p - h) + "D" * b
        h = p - b
    return word


def poly_series_inv(p, N):
    """Inverse of a power series p (p[0] = 1) mod x^(N+1)."""
    inv = [Fr(0)] * (N + 1)
    inv[0] = Fr(1) / p[0]
    for n in range(1, N + 1):
        inv[n] = -sum(p[j] * inv[n - j] for j in range(1, min(n, len(p) - 1) + 1)) / p[0]
    return inv


ok = True
# (1) brute force and (3) bijection round trip
T = {}
for n in range(1, NMAX + 1):
    seen = set()
    for w in dyck_words(n):
        pd = peak_data(w)
        if any(pd[j][0] > pd[j + 1][0] for j in range(len(pd) - 1)):
            continue
        k, comps = to_compositions(w)
        assert all(1 <= b <= i + 1 for i, c in enumerate(comps) for b in c)
        assert k + sum(sum(c) for c in comps) == n
        if from_compositions(k, comps) != w:
            ok = False; print("round-trip failure", w)
        seen.add((k, comps))
        T[(n, k)] = T.get((n, k), 0) + 1
    # surjectivity: every tuple of compositions of total size n-k (parts of c_i <= i) is hit
    def count_tuples(k, m):
        # number of k-tuples of compositions, c_i with parts in [1,i], total size m
        ser = [Fr(1)] + [Fr(0)] * m
        for i in range(1, k + 1):
            ser = series_mul(ser, poly_series_inv([Fr(1)] + [Fr(-1)] * i, m), m)
        return ser[m]
    for k in range(1, n + 1):
        if count_tuples(k, n - k) != T.get((n, k), 0):
            ok = False; print("count mismatch", n, k)
    if len(seen) != sum(T.get((n, k), 0) for k in range(1, n + 1)):
        ok = False; print("injectivity failure at n =", n)
print(f"bijection and inverse verified on all nondecreasing-peak Dyck paths with n <= {NMAX}:", "OK" if ok else "FAIL")

# (2) Bala's series, expanded exactly: sum_k t^k x^k (1-x)^k / prod_{i=2}^{k+1}(1-2x+x^i)
N = NMAX
bala_ok = True
for k in range(1, N + 1):
    num = [Fr(0)] * (N + 1)
    # x^k (1-x)^k
    from math import comb
    for j in range(0, k + 1):
        if k + j <= N:
            num[k + j] += Fr((-1) ** j * comb(k, j))
    ser = num
    for i in range(2, k + 2):
        den = [Fr(0)] * (N + 1)
        den[0] = Fr(1); den[1] += Fr(-2)
        if i <= N:
            den[i] += Fr(1)
        ser = series_mul(ser, poly_series_inv(den, N), N)
    for n in range(1, N + 1):
        if ser[n] != T.get((n, k), 0):
            bala_ok = False; print("Bala series mismatch", n, k, ser[n], T.get((n, k), 0))
print(f"Bala's conjectured bivariate g.f. matches brute force for n <= {N}:", "OK" if bala_ok else "FAIL")
ok &= bala_ok

# (4) OEIS data
i = 0; data_ok = True
for n in range(1, 12):
    for k in range(1, n + 1):
        if A138155[i] != T[(n, k)]:
            data_ok = False
        i += 1
for n in range(1, min(NMAX, len(A048285) - 1) + 1):
    if A048285[n] != sum(T[(n, k)] for k in range(1, n + 1)):
        data_ok = False
print("agreement with OEIS A138155 (rows 1..11) and A048285:", "OK" if data_ok else "FAIL")
ok &= data_ok
print("RESULT:", "nondecreasing-peaks theorem verified" if ok else "FAILED")
sys.exit(0 if ok else 1)
