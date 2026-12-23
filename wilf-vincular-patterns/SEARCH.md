# Literature and priority review

**15 December 2026** · Wilf-equivalence for four vincular patterns

I found no earlier proof or disproof of the equality between the two pairs of patterns in the sources checked. Direct Google Scholar access was blocked. A search can miss unindexed work, new preprints, proofs written in other notation and unpublished results. This is evidence for the choice of problem, not a guarantee of priority.

## Exact problem and attribution

* [Beaton and Britt, arXiv:2612.16039v1, p. 18](https://arxiv.org/pdf/2612.16039v1#page=18) list Conjecture 6.1(1) in December 2026. [Pages 3–4](https://arxiv.org/pdf/2612.16039v1#page=3) distinguish the two established pairs from the unproved equality joining them. Their title concerns a different pattern.
* [Baxter and Shattuck, Conjecture 22(2), preprint p. 19](https://arxiv.org/pdf/1309.7111#page=19), [journal version, 2015](https://doi.org/10.4310/JOC.2015.v6.n1.a2), ask precisely whether 14-2-3 and 2-14-3 are Wilf-equivalent. Their conclusion also gives a barred-pattern formulation, $1\bar3 524$ versus $21\bar3 54$. Their established 14-2-3 versus 41-2-3 equality yields the pair on the right by reversal of 41-2-3.
* [Kasraoui, Corollary 1.7(b) and (c), p. 5](https://arxiv.org/pdf/1201.4317#page=5) proves the equivalence within the first pair. Part (c) also proves 13-24 versus 24-13, the separate assertion in Beaton and Britt's 6.1(2). I excluded that assertion after finding this reference.
* [Bouvel, Guerrini, Rechnitzer and Rinaldi, pp. 1–2](https://arxiv.org/pdf/1702.04529#page=1) identify the avoiders of 2-41-3 with semi-Baxter permutations and discuss the relation to plane permutations. [OEIS A117106](https://oeis.org/A117106) lists the sequence. Agreement with a sequence cannot prove the missing equality.

## Search record

We used the arXiv API for metadata and the Stack Exchange API for MathOverflow. The searches targeted the printed patterns, their symmetries, the conjecture number, the barred versions and the enumerated class.

| Index | Coverage and outcome |
|---|---|
| [arXiv](https://arxiv.org/search/?query=vincular&searchtype=all) | `arxiv` and `arxiv3` returned 100 and 75 records for vincular, Wilf-equivalent or the new preprint identifier. `arxiv2` returned 52 for semi-Baxter, Baxter permutations or plane permutations. Title and abstract screening and targeted full-text checks found the sources above. |
| [MathOverflow via Stack Exchange](https://api.stackexchange.com/2.3/search/advanced?site=mathoverflow&q=vincular&pagesize=100) | `mo` returned [290487](https://mathoverflow.net/questions/290487) about pattern statistics. `mo2` and `mo3` returned unrelated [504180](https://mathoverflow.net/questions/504180) and [71766](https://mathoverflow.net/questions/71766). No direct scraping of mathoverflow.net was needed. |
| [Google Scholar](https://scholar.google.com/scholar?q=%2214-2-3%22+%22semi-Baxter%22+vincular+patterns) | `scholar` contains the automated-query refusal. Searches restricted to the Scholar domain surfaced no resolution. Direct Scholar coverage is incomplete. |
| [Zenodo](https://zenodo.org/records/24871256) | `zen` found one result for vincular and Wilf. Its question compares two length-five patterns. `zen2` and `zen3` found no matches for the preprint number or semi-Baxter. |
| [OpenAlex](https://openalex.org/W7250277239) and [GitHub issues](https://github.com/search?q=%222612.16039%22&type=issues) | `oa` showed zero citations to the new preprint and `github` returned no issues for its number. Both checks have limited value given the recent posting date. |

The proof is for unrestricted permutation length. Its only target is the equality of avoidance counts. The proof does not claim a bijection between the two different update rules, equality of occurrence distributions or priority for the previously known pairs.
