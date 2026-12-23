# Rational roots of ordinary domination polynomials

Research note dated 13 December 2026.

[Proof](output/pdf/roots.pdf) · [LaTeX source](roots.tex) · [Local arithmetic and graph checks](check.py)

**Claim.** The union of rational root sets over all finite connected simple graphs is precisely the nonpositive even integers. Every finite multiset of these roots can occur together in one connected graph, allowing additional roots and higher multiplicity.

## What was open

The historical integer domination root conjecture had already been disproved. [Alikhani and Griswold](https://arxiv.org/pdf/2608.00109#page=5) reported a graph with root −4 and posed the further existence question in section 4. [MathArena](https://matharena.ai/) subsequently gave witnesses for −6 and −8. This answers the existential question in their paper. An [independent construction for connected graphs at −4](https://www.trureturing.org/research/alikhani-griswold-2026-connected-minus-four-family/) also appeared. The new target here is the **complete classification**. I have not found a separately named conjecture asserting the exact answer or an earlier general solution. The graph polynomial counts ordinary dominating sets, which can contain isolated vertices of the induced subgraph. Total domination uses a different polynomial.

The 13 December literature search covered the original paper, references to its authors and title, rational and integer domination roots, the phrases “every negative even integer” and “nonpositive even integers”, and follow-ups on the individual roots. Searches cannot rule out concurrent or unindexed work. This proof is a research draft without external peer review or proof-assistant certification.

## Discovery and audit

1. The ratio for an absent center of a star is the starting point from section 3 of Alikhani and Griswold. At a prescribed value −m, choosing the first leaf count for which the normalized ratio is positive makes that ratio at least m. This supplies a rational base greater than m−1.
2. The obstacle is that adding vertices to encode many coefficients also increases the large term (1−m)^N. The construction encodes each digit using pairs in one clique. The number of adjustable pairs grows quadratically in the clique order. Each center misses at most two sites. Extra centers keep the singleton and empty-set counts unchanged, so only the prescribed pairs affect the change in coverage.
3. In a group of q pieces, the two possible first-clique sizes make their signed weights cancel for identical coverage patterns. One modified copy then leaves just the digit correction. Padding prevents a contribution from selections outside the core alone.
4. The two modular conditions in the last section have different jobs. One clears powers of m and one clears powers of m−1. Choosing the number of extra nonedges by the Chinese remainder theorem makes them compatible. All digits then follow from division with remainder.
5. The graph is explicit but extremely large. Even for m = 4 the proof gives t = 5, A = 256, B = 13 and c = 7680. For a deterministic description use the least allowed batch count, reserve pairs in lexicographic order and modify the first requested pairs in each group. The proof gives existence without an edge list.

## Reproduction

Run `python3 check.py` with Python 3.9 or newer. No external packages are needed. Typeset with `tectonic -o output/pdf roots.tex` in a configured Tectonic installation.

Observed output follows.

```
PASS: 65 direct graph evaluations
PASS: 142 pair pattern comparisons
PASS: parameter, modular and digit checks for even m from 4 to 100
```

The first tests compare the normalized graph formula with a direct sum over vertex subsets of small graphs. The second tests check the change of coverage by inclusion–exclusion using small digit alphabets. The third tests check the capacity inequality, modular selection of p/L, sample congruence lifts and rational base expansions. They do not construct the full graphs or serve as the proof. The PDF derives the exact cancellation symbolically for all even m.
