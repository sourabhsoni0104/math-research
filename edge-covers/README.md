# Three conjectures on edge covers

Research draft dated 15 December 2026

[Six-page proof](output/pdf/edge-cover.pdf) · [LaTeX](edge-cover.tex) · [Typeset research notes, code and results](output/pdf/supplement.pdf) · [Supplement source](supplement.tex) · [Exact checks](check.py) · [Observed output](checks.txt)

**Main result.** For a graph of minimum degree two, the zeros of the ordinary edge-cover polynomial cannot be exactly $0$ and $-2$. The same counting argument proves that the polynomial determines every complete bipartite graph with both parts of size at least two, in conjunction with the previously known results described below. Both statements were conjectured in 2013. A shorter, independent argument gives an infinite family contradicting a 2011 conjecture about real roots.

The arguments are proposed proofs. No external referee or proof assistant has checked them. The search below found no earlier full proofs of the two 2013 statements. Priority cannot be guaranteed, particularly for the 2011 counterexample.

## Guide to the proofs

- **Pages 1–2, real roots.** First check two triangles sharing one vertex directly. For arbitrary cycles cut each one at the shared vertex. The omitted edges in each list cannot be consecutive. Concatenating two such lists twice cancels the term for the uncovered shared vertex. The resulting polynomial depends only on the total number of edges. Its zeros come from a path adjacency matrix, with an extra linear factor and zeros at the origin.
- **Pages 3–4, the counting lemma.** For a connected graph with minimum degree at least two, suppose the edge count is $2q$, the least cover size is $q$, and exactly $q$ vertices have degree two. There are at most $2^q-2$ minimum covers except for a possible count of seven when $q=3$. Equality at $2^q-2$ characterizes $K_{2,q}$ within this class.
- **Page 5, the two applications.** A putative two-root graph would require $2^q$ minimum covers in each component. A graph sharing the polynomial of $K_{2,q}$ requires $2^q-2$. Irreducibility after removal of the zero roots ensures connectivity for the latter application.
- **Page 6, larger parts.** For $q>2p$ and $p\ge 3$, the calculation of Akbari and Oboudi gives an independent set $A$ of $q$ vertices of degree $p$. After subtracting the contribution of subsets of $A$ in inclusion–exclusion, the first remaining exponent detects the smallest degree on the other side. That degree must be $q$. The published Theorem 12 supplies the entire range $2\le p\le q\le 2p$.

## Development and checks of the argument

The starting point for the counting lemma was the coincidence of the highest coefficients and the lowest exponent in the two problems. The lowest exponent converts to a matching number, so the [Tutte–Berge formula](https://homepages.cwi.nl/~lex/files/tutteb.pdf) gives a vertex set $S$ for which the component lower bounds on cover size add up to $q$. This suggests counting choices locally before asking which ones cover $S$.

Three details matter.

1. Take a set of **largest cardinality** among the maximizers. A leaf in a nonsingleton odd component could otherwise allow shapes other than cycles. Moving the leaf's neighbor into $S$ creates at least two odd components in place of one.
2. If $S$ is nonempty, every component has an edge to it by connectivity. Counting edges shows that each component has exactly its order plus one incident edges. Comparing the degree-two count with the required number of cover edges then reduces all nonsingletons to triangles. At least three choices miss the attachment vertex if there is any triangle.
3. If $S$ is empty, the argument using edges to $S$ does not apply. The order and degree sum force a five-vertex graph with two vertices of degree three. The minimum-cover count is six or seven according as these vertices are nonadjacent or adjacent. The distinction is necessary for the sharp statement.

## Sources and prior work

The numbering refers to published versions.

- [Akbari and Oboudi, *On the edge cover polynomial of a graph*](https://doi.org/10.1016/j.ejc.2012.05.005), European Journal of Combinatorics 34 (2013), 297–321. [Searchable text](https://www.researchgate.net/publication/257048320_On_the_edge_cover_polynomial_of_a_graph). Conjecture 1 on p. 309 states complete bipartite uniqueness. Conjecture 2 on p. 319 excludes the two specified roots at minimum degree two. The latter was also restated in [Alikhani's survey](https://doi.org/10.1155/2013/195818).
- [MathWorld](https://mathworld.wolfram.com/EdgeCoverPolynomial.html) attributes complete bipartite uniqueness to the 2013 paper. The [earlier manuscript](https://janos.cs.technion.ac.il/COURSES/236603-11/oboudi.pdf) also announces it broadly, but Remark 2 leaves the large-part regime unsettled. In the journal text, Theorem 12 gives isomorphism for the bounded-ratio regime and bipartiteness for $p\ge 3$ and $q>2p$. It is immediately followed by the explicit conjecture. The distinction matters especially for $p=2$ and $q>4$.
- [Csikvári and Oboudi, *On the roots of edge cover polynomials of graphs*](https://doi.org/10.1016/j.ejc.2011.06.009), European Journal of Combinatorics 32 (2011), 1407–1416. [Author copy, Conjecture 5.2](https://csikvarip.web.elte.hu/On%20the%20roots%20of%20edge%20cover%20polynomials%20of%20graphs.pdf#page=11). Their $\delta$ denotes minimum degree. Their neighboring Conjecture 5.1 concerns a modulus bound and was addressed in [Bencs, Csikvári and Regts](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v28i4p14).
- [Alayont and Selek, *Graphs with Real-Rooted Edge Cover Polynomials*](https://www.ams.org/journals/abs/2025-46-01/1203.pdf#page=99), JMM 2025, abstract 1203-05-44337. It announces infinite families without describing them. I could not verify which examples the talk included. Shared-vertex cycles may have been known to them. [Kennedy's 2023 abstract](https://scholarworks.gvsu.edu/mathundergrad/7/) describes total counts in joined graphs, a different question.

Searches on 15 December 2026 combined author names, conjecture numbers, edge-cover and edge-covering polynomial variants, two distinct roots, minimum degree, E-uniqueness, complete bipartite graphs, real-rootedness, butterfly, bowtie, friendship, and joined cycles. I checked the primary statements against the survey and looked for follow-ups and counterexamples. Some sources were available only as abstracts. Unindexed work and simultaneous results remain possible.

## Reproduce the checks

From this folder with Python 3.10 or later, run

```sh
python3 check.py
```

The script uses only the standard library. One method counts selected edges by the vertex set covered. A second uses inclusion–exclusion over induced subgraphs. The checks cover 49 pairs of cycle lengths with sum at most 18 and all 12,332 labelled simple graphs with minimum degree at least two on at most six vertices. The small-graph test includes disconnected graphs and compares against every possible complete bipartite target with both parts at least two and at most 15 edges. No floating-point root test is used. The checks are independent of the general arguments.

Build both PDFs from this directory with a configured Tectonic installation. The supplement includes the verification log and source listings directly from disk.

```sh
mkdir -p output/pdf
tectonic -o output/pdf edge-cover.tex
tectonic -o output/pdf supplement.tex
```
