"""Check 4: agreement with the data published in the OEIS (independent computations).

Embedded below are the data lines of OEIS entries as retrieved on 2026-11-28
(OEIS content is available under CC BY-SA 4.0, https://oeis.org/LICENSE):
  A258219  square array, read by antidiagonals:  A(n,k) = sum_P prod_p (x_p + k y_p)/y_p
  A258222  square array, read by antidiagonals:  A(n,k) = sum_P prod_p (k x_p + y_p)/y_p
  A005411, A000698, A005412  (QED Feynman-diagram counts; columns k=0,1,2 of A258219)

The theorem predicts A258219(n,k) = f_n(1,k) and A258222(n,k) = f_n(k,1), where f_n(al,be)
comes from the Riccati recurrence f_{n+1} = (2 al n + al + be - 1) f_n + sum f_i f_{n-i}.

Optional: pass the path of a downloaded b-file (e.g. b258219.txt from
https://oeis.org/A258219/b258219.txt) to compare many more antidiagonals:
    python3 04_oeis_data.py --bfile258219 /path/to/b258219.txt
"""
import sys
from common import riccati_sequence

A258219 = [1,1,1,1,2,4,1,3,10,25,1,4,18,74,208,1,5,28,153,706,2146,1,6,40,268,1638,8162,26368,
           1,7,54,425,3172,20898,110410,375733,1,8,70,630,5500,44164,307908,1708394,6092032,
           1,9,88,889,8838,82850,702844,5134293,29752066,110769550]
A258222 = [1,1,1,1,2,2,1,3,10,5,1,4,24,74,14,1,5,44,297,706,42,1,6,70,764,4896,8162,132,
           1,7,102,1565,17924,100278,110410,429,1,8,140,2790,47650,527844,2450304,1708394,1430,
           1,9,184,4529,104454,1831250,18685164,69533397,29752066,4862]
A005411 = [1,1,4,25,208,2146,26368,375733,6092032,110769550,2232792064,49426061818,1192151302144,
           31123028996164,874428204384256,26308967412122125,843984969276915712,28757604639850111894,
           1037239628039528906752,39481325230750749160462]                       # offset 0
A000698 = [1,1,2,10,74,706,8162,110410,1708394,29752066,576037442,12277827850,285764591114,
           7213364729026,196316804255522,5731249477826890,178676789473121834,5925085744543837186,
           208256802758892355202,7734158085942678174730]                         # offset 0
A005412 = [1,3,18,153,1638,20898,307908,5134293,95518278,1961333838,44069970348,1075902476058,
           28367410077468,803551902237828,24342558819042888,785445178323709773,26896354975287884358,
           974297972094661642518,37225733779871789177628,1496237868417003741147438]  # offset 1


def antidiagonals(seq):
    """Yield (n, k, value): antidiagonal d lists A(0,d), A(1,d-1), ..., A(d,0)."""
    i, d = 0, 0
    while i < len(seq):
        for n in range(d + 1):
            if i >= len(seq):
                return
            yield n, d - n, seq[i]
            i += 1
        d += 1


ok = True
cache = {}
def f(al, be, n):
    key = (al, be)
    if key not in cache or len(cache[key]) <= n:
        cache[key] = riccati_sequence(al, be, max(2 * n, 25))
    return cache[key][n]

cnt = 0
for n, k, v in antidiagonals(A258219):
    cnt += 1
    if f(1, k, n) != v:
        ok = False; print("A258219 mismatch", n, k, v)
print(f"A258219: {cnt} terms (antidiagonals 0..9) agree with f_n(1,k)")
cnt = 0
for n, k, v in antidiagonals(A258222):
    cnt += 1
    if f(k, 1, n) != v:
        ok = False; print("A258222 mismatch", n, k, v)
print(f"A258222: {cnt} terms (antidiagonals 0..9) agree with f_n(k,1)")
# columns of A258219: k=0 -> A005411(n) (n>=0 here), k=1 -> A000698(n+1), k=2 -> A005412(n+1)
for name, data, k, shift in [("A005411", A005411, 0, 0), ("A000698", A000698, 1, 1), ("A005412", A005412, 2, 0)]:
    # A005412 has offset 1, so its list index i corresponds to A005412(i+1); f_n(1,2) = A005412(n+1)
    good = all(f(1, k, n) == data[n + shift] for n in range(len(data) - shift))
    ok &= good
    print(f"column k={k} of A258219 vs {name}: {len(data) - shift} terms", "agree" if good else "DISAGREE")

if "--bfile258219" in sys.argv:
    path = sys.argv[sys.argv.index("--bfile258219") + 1]
    vals = []
    for line in open(path):
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        idx, val = line.split()[:2]
        vals.append(int(val))
    bad = 0
    for n, k, v in antidiagonals(vals):
        if f(1, k, n) != v:
            bad += 1
    print(f"b-file {path}: {len(vals)} terms compared, {bad} mismatches")
    ok &= (bad == 0)

print("RESULT:", "all OEIS data agree with the theorem" if ok else "FAILED")
sys.exit(0 if ok else 1)
