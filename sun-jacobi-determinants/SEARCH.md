# Literature and priority review

**15 December 2026** · Zhi-Wei Sun, Conjecture 5.6(ii)

I found no earlier resolution of the clause for odd $n>69$ with $n\equiv9\pmod{60}$ in the material checked below. Direct Google Scholar access was blocked. This review cannot establish priority or exclude unindexed, private or differently worded results.

## Sources and scope

- [Sun, *Problems and results on determinants involving Legendre symbols*, v8, 28 July 2024](https://arxiv.org/pdf/2405.03626v8#page=22). Equation (5.1) on page 22 fixes the simultaneous row and column range. [Page 23](https://arxiv.org/pdf/2405.03626v8#page=23) gives the full universal claim in Conjecture 5.6(ii). Remark 5.6 reports tests below 2000. There is no prime or squarefree hypothesis in (ii). Part (i) concerns a different condition.
- [Guo Li and Xiaojun Yan, *On Sun's Conjectures for Truncated Jacobi-Symbol Determinants via Supersingular Elliptic Curves*, v2, 23 October 2026](https://arxiv.org/pdf/2608.08509v2#page=2). The abstract states partial coverage. Theorem 1.1(f) and Remark 1.2 specify part (i) and the $11,19\bmod20$ cases of (ii). The modulus here is $9\bmod20$. The counterexample is consistent with their theorem.

SHA-256 of the two PDFs inspected, in the order above

```
a97c47597c74183734f344c253ebece014812bce6c378b0b5970a6f698abb702  2405.03626v8.pdf
78f72c0cad29fcd7908f053b4556f8f5b8062078d233d0f747157027a5e59ffd  2608.08509v2.pdf
```

## Searches

Counts refer to results returned when checked. Index searches were screened by title and available metadata, with closer inspection of the likely matches.

| Database | Result |
|---|---|
| [arXiv API](https://export.arxiv.org/api/query) | 40 determinant records under Jacobi symbols, Legendre symbols or Sun. A second search for 5469 or the paper number returned three unrelated records. Li and Yan give the partial result above. [Yang, Yang and Zhang](https://arxiv.org/abs/2606.22548) address Conjecture 3.4. |
| [MathOverflow via Stack Exchange](https://api.stackexchange.com/docs/advanced-search) | The searches `Jacobi determinant Sun` and `Legendre determinants Sun` returned zero questions. The broader `Legendre determinant` yielded 18 questions. No matching resolution surfaced. I used the API and indexed pages because scripted site access is restricted. |
| [Google Scholar query](https://scholar.google.com/scholar?q=Sun+%22Jacobi%22+%22determinants%22+%225469%22) | Automated access returned a block page. The web tool could not open the results. An indexed web search restricted to the Scholar domain produced no relevant hit. Direct Scholar coverage remains unverified. |
| [OpenAlex](https://openalex.org/W4396786620) | Twelve records citing either of the two papers. [Shuo Zhang's paper](https://doi.org/10.5281/zenodo.24887309) concerns Conjecture 5.1(ii) and (iii). |
| [Zenodo](https://zenodo.org/) | Searches included the paper identifier, conjecture number, 5469, Jacobi, truncated determinant and Sun. [Chen–Sun determinant roots](https://zenodo.org/records/24453849) concerns a different Jacobi symbol. [Near-corner inverse data](https://zenodo.org/records/24699428) treats prime-modulus Legendre determinants. |
| GitHub and general search | The [formalization referring to Sun's paper](https://github.com/lefttosolve2/open-math-agents/pull/287653/files) splits two statements about linear combinations of symbols. Neither is 5.6(ii). Searches combining 5469, 1823, 5.6(ii), truncated determinants and the residue condition found no earlier counterexample. |

The mathematical disproof depends only on the frozen claim and the checked proof. The search supports a provisional assessment of novelty.
