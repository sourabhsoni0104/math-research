# Nonreal zeros for matroid independence polytopes

Research note, 13 December 2026.

[Read the proof](output/pdf/nonreal.pdf) · [LaTeX source](nonreal.tex) · [Exact checker](verify.py)

The target is Warut Thawinrak's [Conjecture 6.3, p. 24](https://arxiv.org/pdf/2612.13314#page=24), posted 8 December 2026. It predicts that the Ehrhart numerator of every integral polymatroid has only real zeros. The note gives a disproof and shows that the number of distinct nonreal conjugate pairs can be arbitrarily large even among independence polytopes of rank-two matroids.

## How to check the result

- Page 1 identifies the polytope and checks the hypotheses.
- Page 2 suffices for a short disproof with an integer calculation. Run `python3 verify.py` from this directory. It uses the Python standard library and no external files. It computes the coefficients from the inequalities of the polytope, compares them against a second derivation, and checks the sign before rounding anything.
- Pages 3–5 give a separate analytic proof of the family theorem. They need no computed coefficients. The order of limits matters. First take the big block size to infinity for a fixed gap. Analyze the resulting entire functions as the gap varies. After finding a suitable gap, fix it and return to all sufficiently large block sizes.
- To typeset the note with a configured Tectonic installation, run `tectonic -o output/pdf nonreal.tex`.

Observed verifier output with Python 3.15.3 follows.

```text
Both counts agree on all 1001 coefficients.
Floors of 10^21 times (Q, Q', Q'') at 1663: [-30339, -2792, -340]
PASS: Q'^2 - Q Q'' < 0 by exact integer arithmetic.
```

## How the construction arose

[Houshan Fu's paper](https://arxiv.org/pdf/2609.37439) gave the starting point. Its rank-two **base** polytopes enforce total weight exactly two. Fu reverses the numerator, rescales near its high-degree end and detects a failure of the Laguerre inequality. Simply citing that failure would leave a gap here. Passing to an **independence** polytope allows weight below two, which changes the polynomial. Even a small change in coefficients can change real-rootedness.

Adding a singleton block for slack and compensating for its upper bound gives the second calculation on page 2. For the family theorem a more useful observation is that the leading reversed coefficients come from the first interior lattice points. Once the required ones are subtracted, putting an extra unit in one of the fixed small blocks costs a power of the large block size. This explains why the limiting series depends only on the total size of the small blocks. The Fourier representation then makes it possible to force many different zeros by exploiting vanishing amplitudes.

For the concrete example, the phase in (3) suggests a gap. With small block size 6 and angle π/6 the phase is 3π/4 + δ(π/6 − 1/√3). Taking δ = 73 puts this close to −π/2, which just flips the sign of the limiting function compared with π/2. For degree d = 1000 the big blocks are then 994 and 1067. To select a test point I used the heuristic scale d(d+D) for the two large binomial factors, where D = 68. In the normalization on page 2 this gives x near (73²/3)/(1+68/1000), hence 1663. These choices only locate a witness. The sign proof uses integer arithmetic throughout.

## Literature and scope

- [Ferroni Rivetti's 2021 thesis, Conjecture 5.1.2, p. 80](https://amsdottorato.unibo.it/id/eprint/9945/1/FerroniRivetti_Luis_tesi.pdf#page=94) states two assertions together. The independence-polytope assertion is also contradicted here. Fu already disproved the base-polytope assertion. No priority is claimed for that disproof.
- [A separate note on Thawinrak's Conjecture 6.1](https://www.trureturing.org/research/thawinrak-2026-magic-positivity/) explicitly leaves 6.3 open in its scope assessment. Its counterexample to magic positivity still has a real-rooted numerator.
- Searches on 13 December 2026 included the arXiv identifier, author and conjecture number, integral polymatroids and real-rootedness, and Ferroni, Fu, independence polytopes, Ehrhart numerators and counterexamples. I found no prior resolution of 6.3 or of the independence assertion. This is a literature check, not a guarantee of priority. Unindexed and simultaneous work may exist. The note has not undergone peer review or formal proof verification.
