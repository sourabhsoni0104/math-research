# Stanley's Sylow cycle polynomials for odd primes

**15 December 2026 • Lean 4.36.0 • Mathlib v4.36.0**

[Read the three-page proof](output/pdf/Stanley-proof.pdf) · [Frozen statement](Lab/Lab/Statement.lean) · [Main proof](Lab/Lab/Main.lean) · [Source and priority review](SEARCH.md)

## What was proved

Richard P. Stanley asks in [Chapter 7, Exercise 4(g)](https://math.mit.edu/~rstan/ec/newexer.pdf#page=28) whether the recurrence for his cycle polynomials has any further factorization outside the primes 2 and 5.

Put $f_0=X$. For every prime $p$ define

$$G_k=f_k^{p-1}+(p-1)p^{p^k-1},\qquad f_{k+1}=f_kG_k.$$

* **Lab.main_theorem** proves $G_k$ is irreducible over the rationals for every prime $p\notin\{2,5\}$ and every $k\ge0$. This answers Stanley's question across all eligible primes and all stages.
* **Lab.five** proves the product identity and irreducibility of both Sophie Germain factors at every stage for $p=5$. This also answers the companion question in [Jandhyala, `7](https://doi.org/10.5281/zenodo.24353376).
* **stanley** in [Verify.lean](Verify.lean) derives the original formulation for any sequence of integer polynomials satisfying the source's base case at 1 and recurrence for positive indices.

This is a machine-checked result. The searches found no earlier resolution of these claims. Google Scholar blocked the direct request, so priority remains unconfirmed. No external publication or peer review is claimed.

## How the source is represented

In [Stanley's exercise](https://math.mit.edu/~rstan/ec/newexer.pdf#page=27) part (d) identifies the cycle enumerator by the recurrence. Part (g) asks about further factorization. The [author's addendum](https://mathoverflow.net/q/489315) isolates precisely $G_k$. The statement uses the given recurrence. It does not require a new proof of the group enumeration in part (d).

* `Lab.cycles` uses $p$ for Stanley's $r$ and Mathlib's polynomial variable $X$ for his $q$. Extending the recurrence to $f_0=X$ gives $f_1=X^p+(p-1)X$. This extension also proves irreducibility of the first nontrivial factor at stage zero.
* `Lab.layer` is $G_k$. Thus $f_k=X\prod_{i<k}G_i$. The extra factorization concerns each $G_i$, since $f_k$ already comes with the displayed product. Standard `Polynomial.map` sends integer coefficients into the rationals and `Irreducible` has its usual Mathlib meaning.
* `Lab.sophie k u` abbreviates $f_k^2+2u f_k+2u^2$. Substituting the two signs of $5^{(5^k-1)/4}$ gives exactly the factors from part (f). Page 3 of the note translates the result to the scaled iterates in Jandhyala's question.

## Proof map

| Source | Role |
|---|---|
| [Recurrence](Lab/Lab/Recurrence.lean) | Monicity, degree, constant term and reduction modulo $p-1$. |
| [Powers](Lab/Lab/Powers.lean) | Rules out odd prime powers and four times a fourth power by elementary factorizations. |
| [Binomial](Lab/Lab/Binomial.lean) | Proves irreducibility of $X^{p-1}+p-1$ for the eligible primes, via a quadratic extension and norms. |
| [Degree](Lab/Lab/Degree.lean) | Uses integer resultants to prove $d v_2(p-1)=(p-1)p^k v_2(A(0))$ for a monic divisor $A$ of degree $d$. |
| [Main](Lab/Lab/Main.lean) | A root generates a field containing a root of the binomial. This forces $p-1$ to divide its degree, while the valuation equality forces $p^k$ to divide it. |
| [Five](Lab/Lab/Five.lean) | At 5 every nonconstant factor has at least half the full degree. Both explicit factors attain that minimum. |

The integrated version retains the exact valuation equality for the companion theorem. All claims above were checked together in the final build.

## Reproduce the verification

Run from this directory. It contains its own Lake project and the repository's unchanged gate, preserving the pre-existing frozen project at the repository root. The archive includes a regular copy of the same gate. Install Lean via elan and have Bash and `sha256sum` on the path. For a new checkout, fetch the locked dependencies and Mathlib cache first.

```sh
(cd Lab && lake exe cache get)
./reproduce.sh
```

The existing workspace already has the dependencies. The locked Mathlib revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [gate](gate.sh) verifies the statement hash, scans the sources, compiles the proof and checks the permitted dependencies. The script then checks [Verify.lean](Verify.lean) and the companion theorem. A fresh build using the shared dependency cache rebuilt all seven project modules. See [gate result](runs/checks/gate.txt), [main dependency report](runs/checks/axioms.txt) and [fresh verification](runs/checks/fresh.txt). The generated gate probe warns about an unused negative alternative because its positive branch succeeds.

The statement SHA-256 is `a2100ce148e0a15e3e5f36863e3b61acc94e46c763cf55f458548f5d3e90c876`. Only `propext`, `Classical.choice` and `Quot.sound` appear in the dependency reports. No new foundational assumptions were introduced.

To typeset the note, use `mkdir -p scratch/tmp/pdfs`, `tectonic -o scratch/tmp/pdfs proof.tex` and `python3 make_note.py` with ReportLab and pypdf installed.
