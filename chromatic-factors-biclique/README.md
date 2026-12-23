# Prescribed chromatic factors from two cliques

[Six-page proof](output/pdf/biclique.pdf) · [LaTeX](biclique.tex) · [Constructor](construct.py) · [Independent checker](verify.py) · [Check log](checks.txt)

**Status on 13 December 2026.** A proposed proof in all degrees, with exact computational checks. The general proof has yet to receive external mathematical review or formal verification. The Lean code in the sibling chromatic project concerns a different argument.

## The claim

For every nonconstant monic polynomial f with integer coefficients, we can choose positive integers N and k and a graph G consisting of two cliques of orders d = deg f and k, with specified cross edges, so that

    P_G(q) = q(q−1)⋯(q−k+1) f(q−N).

The graph is simple and connected. Every nonempty subset of the first clique appears as a cross-neighborhood. No rescaling of f is needed. Repeated factors are permitted. For fixed d, the construction gives k and N at most a degree-dependent constant times the square of the coefficient height.

This would imply the translation conjecture for algebraic integers, with the additional property that all roots outside the translated factor are rational integers. It also preserves the full splitting field. It does not by itself imply the multiplication and power conjectures or solve the classical inverse Galois problem.

## Prior work and scope

- [Hamish Julian Gilmore, 2015](https://researchcommons.waikato.ac.nz/server/api/core/bitstreams/5a6a7391-af74-4458-bc86-9abba4557b58/content) states the targets as Conjectures 6.3 and 7.1. See also Proposition 6.8 for signed data. His term biclique means the union of two cliques with arbitrary cross edges.
- [Cameron and Morgan, 2017](https://emis.de/ft/29131) give the original translation assertion as Conjecture 4. [Bohn, 2012](https://doi.org/10.46298/dmtcs.3061) discusses the 2008 origin and low degrees.
- [Delbourgo and Morgan, 2019](https://doi.org/10.1016/j.dam.2018.10.033) give a search for the specified factor conditional on the existence of a suitable biclique.
- [Eriksson, 1 December 2026](https://airr.science/papers/ARR-2026-63A0BQ2WPB8Y7B0N/versions/v1/) claims a realization permitting a scale factor and using a path with a clique. That earlier result already addresses the unrestricted splitting-field question. The proposed contribution here concerns two cliques, integer translation alone, and the exact remaining factor.

Searches for Gilmore's numbered claims, universal biclique constructions, chromatic factors and the translation conjecture did not turn up a prior full solution to these specific two-clique claims. Priority and correctness remain subject to independent checks.

## Reproduce

Use Python 3.10 or later, standard library only. Run from this directory.

```sh
python3 -B verify.py
python3 -B test.py
python3 -B construct.py 1 0 3 0 3 0 1 > my-example.json
python3 -B verify.py my-example.json
```

The input lists coefficients in ascending order, including the leading 1. The example asks for (x²+1)³. With a configured Tectonic installation, rebuild the PDF with `tectonic -o output/pdf biclique.tex`.

The JSON stores f, N and an array of column counts. For a nonzero bit mask T, the entry at index T−1 is the number of vertices in the second clique whose neighbors in the first clique are the set bits of T. The least significant bit denotes vertex 1. The second clique size k is the sum of the array. Each graph is specified exactly in compressed form. The counts can be enormous, and the generator's running time grows rapidly with degree. The examples are intended as proof witnesses, without any minimality claim.

## Review notes

1. **Integer seed.** The change from monomials to falling factorials is integral and invertible. The deletion polynomials on page 3 give an integral basis because two families of differences give monic polynomials degree by degree in opposite parities. No denominator is introduced in the constant term of the deformation.
2. **Positive leading coefficients.** The uniform model has strictly positive counts for all nonempty types under subset inversion. The rational approximation changes only the incident pair weights among the quadratic terms. Their solution is continuous near the real model. The exact test in the constructor requires every resulting leading count to remain positive.
3. **No rounding in the identity.** The real Hermite roots are only an existence argument for good rational parameters. The program brackets the positive roots with rational endpoints and uses symmetric approximations. The grid bound d+1 suffices because the recurrence identifies the Hermite polynomial with the characteristic polynomial of a symmetric tridiagonal matrix with off-diagonals √1 through √(d−1) and zero diagonal. Its maximum absolute row sum is less than d+1. All corrections are solved over the rationals and the final identity is checked coefficient by coefficient in X and t.
4. **No interference between corrections.** A block of size s+1 varied by a multiple of t contributes at total degree at most d−s. The permitted variations all contain vertex 1, so they occur at most once in each product. All the deletion matrices omit that vertex. Their invertibility follows directly from distinct rational interpolation points and the invertible differential operator.
5. **A graph at the end.** Constant terms are integral, so a common multiple of the other denominators gives integral counts. Increasing that multiple eventually makes every count positive. The shift cancels the signed offset and yields a genuine coloring count.
6. **Independent verification.** The checker computes matchings across missing cross edges. It evaluates the extension polynomial at d+1 points, enough for an exact polynomial identity in degree at most d. It imports no generator code. The test script rebuilds the six saved certificates, checks 36 more deterministic inputs and checks rejection of a corrupted certificate.

The principal review targets are the integral basis on page 3 and the correction argument on page 5. No public submission has been made.
