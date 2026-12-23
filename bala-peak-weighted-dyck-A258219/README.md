# Proof of Bala's Riccati conjecture for peak-weighted Dyck paths (OEIS A258219)

**Conjecture (P. Bala, 2022, OEIS A258219; still listed as open as of Nov 2026).**
Let A(n,k) be the sum over Dyck paths of semilength n of the product over peaks (x_p, y_p)
of (x_p + k y_p)/y_p. Then G(k,x) = Σ A(n,k) xⁿ satisfies
2x²G′ + 1 + (kx − 1)G + xG² = 0, and hence has the S-fraction with coefficients
k+1, 3, k+3, 5, k+5, 7, …

**Status update (2026-12-15):** an independent machine-checked (Lean) proof of the A258219
statement for k ∈ ℕ was merged into the lefttosolve.com repository on 2026-11-28
([PR #43964](https://github.com/lefttosolve2/open-math-agents/pull/43964)). Our proof was found
independently the same day but was never published. The nondecreasing-peaks result
(A048285/A138155) still appears on no tracker, GitHub issue or Zenodo record, and the OEIS
still lists it as a conjecture.

**Result: proved**, in the more general form with peak weight (αx_p + βy_p)/y_p.
F = Σ aₙxⁿ is the unique power-series solution of 2αx²F′ + 1 + ((α+β−1)x − 1)F + xF² = 0,
i.e. aₙ₊₁ = (2αn + α + β − 1)aₙ + Σᵢ aᵢaₙ₋ᵢ. Equivalently, F is the S-fraction with
c₂ⱼ₋₁ = (2j−1)α + β and c₂ⱼ = 2jα + 1.

**Proof idea.** Take the generating function B(x,q) of weighted path *prefixes* (x marks
down-steps, q the final height). It satisfies a linear first-order PDE with a unique
solution, and B = (1−q)F/(1−qF) solves that PDE exactly when F solves the Riccati equation.

**Also proved** (appendix): Bala's 2017 conjectured g.f. for Dyck paths with nondecreasing
peaks (OEIS A048285 / A138155), by a bijection with tuples of bounded-part compositions.

## Files
- `paper/peak_weighted_dyck_paths.pdf` (and the `.tex` source): full write-up with proofs and references.
- `NOTES.md`: research log covering how the problem was chosen, the status checks, dead ends, and how the proof was found.
- `verify/run_all.sh [b258219.txt]`: runs every check below.
- `verify/`: exact-arithmetic checks. Run from inside `verify/`:
  - `python3 01_brute_force.py`: polynomial identity for n ≤ 10, by brute force on a unisolvent grid.
  - `python3 02_symbolic_identities.py`: the key lemmas, symbolically (needs `pip install sympy`).
  - `python3 03_prefix_identities.py`: prefix identities, exactly for d ≤ 12 and at random parameter points for d ≤ 40.
  - `python3 04_oeis_data.py [--bfile258219 b258219.txt]`: agreement with OEIS data. All 10,011 b-file terms match.
  - `python3 05_nondecreasing_peaks.py`: the appendix theorem, n ≤ 14.

All five checks passed on 2026-11-28.
