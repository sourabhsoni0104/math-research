# Wilf-equivalence for four vincular patterns

[Five-page proof](output/pdf/Wilf-Equivalence-for-Four-Vincular-Patterns.pdf) · [LaTeX source](output/latex/Wilf-Equivalence-for-Four-Vincular-Patterns.tex) · [Search record](SEARCH.md)

For every length $n\geq0$, the numbers of permutations avoiding **2-14-3**, **2-41-3**, **14-2-3** and **3-2-14** are equal. In particular this proves the equality of **14-2-3** and **2-14-3** asked for by [Baxter and Shattuck, Conjecture 22(2)](https://arxiv.org/pdf/1309.7111#page=19). The full statement appears in [Beaton and Britt, Conjecture 6.1(1)](https://arxiv.org/pdf/2612.16039v1#page=18). Priority remains subject to the limitations in the search record.

## Reproduction

Run these commands from the directory containing this file. The project uses Lean 4.36.0 and Mathlib v4.36.0. A new setup needs elan, Git, dependency access, Bash, `sha256sum` and Python 3.8 or later. The archive omits build products and dependencies.

```sh
(cd Lab && lake exe cache get)
./reproduce.sh
```

For just the frozen statement, run `./gate.sh`. To typeset the paper separately, run `tectonic -o output/pdf output/latex/Wilf-Equivalence-for-Four-Vincular-Patterns.tex`. The Lean build is independent of the typesetting and Python steps.

The fresh build used the installed Mathlib packages and an empty local build directory. [The gate](gate.sh) checks the [statement hash](runs/checks/statement.sha256), scans the source, builds the proof, and checks the result against the frozen proposition. [Verify.lean](Lab/Verify.lean) also inspects the direct formulation and the historical two-pattern equality. All three theorems use only `propext`, `Classical.choice` and `Quot.sound`. Build messages include module and classical-scope style warnings. The gate also reports its unused negative branch because the positive proof succeeds.

## What the definitions count

[Statement.lean](Lab/Lab/Statement.lean) uses `(List.range n).permutations`. The rows of this table follow the order of the equalities in the source paper. `Bad` requires a low value $y$, high value $d$ and witnesses $y<v<u<d$. The pair is adjacent because `Avoid` splits the list at two consecutive entries. All other gaps can be empty.

| Printed pattern | `split` | `before` | Test on the word used by `Avoid` |
|---|---|---|---|
| 2-14-3 | true | true | 3-41-2 on the reverse |
| 2-41-3 | true | false | 3-14-2 on the original, equivalent by value complement |
| 14-2-3 | false | true | 3-2-41 on the reverse |
| 3-2-14 | false | false | 3-2-14 on the original |

The comment in the frozen file names the counts by their printed patterns. The second uses a symmetry. [Complement.lean](Lab/Lab/Complement.lean) separately proves the equivalence with the literal 2-41-3 predicate, including the permutation of the underlying enumeration. The direct predicate requires a left witness $a$ and a right witness $b$ around adjacent $xy$ with $y<a<b<x$.

## Proof guide

1. [Sites](Lab/Lab/Sites.lean), [Scan](Lab/Lab/Scan.lean) and [Words](Lab/Lab/Words.lean) turn insertion of the maximum into a rule on words of record indicators at legal sites. The side of the insertion gives the same list of cuts in either orientation.
2. [Defs](Lab/Lab/Defs.lean), [Encode](Lab/Lab/Encode.lean) and [Walk](Lab/Lab/Walk.lean) turn runs of zeros into stack entries. Each history is counted with the multiplicity of its choices.
3. [Decompose](Lab/Lab/Decompose.lean) splits at the last visit to the bottom of a stack. The reserve is the bottom entry. An arbitrary initial reserve makes the suffix another history of the same kind.
4. [Algebra](Lab/Lab/Algebra.lean) derives the second system from the first in a ring with explicit shift and uniqueness hypotheses. [Series](Lab/Lab/Series.lean) proves these hypotheses for Mathlib power series over endomorphisms of integer sequences.
5. [Main](Lab/Lab/Main.lean) gives `Lab.stack_identity`, `Lab.main_theorem`, `Lab.literal_theorem` and `Lab.baxter_shattuck`. Evaluating the series at initial reserve zero on the constant sequence of ones counts all histories.

[check.py](check.py) independently enumerates four-element subsequences with their eligible adjacent positions through length eight and expands both stack rules through length fifteen. The general theorem uses neither table.
