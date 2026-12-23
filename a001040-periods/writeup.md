# Least periods of A001040 and its even subsequence

**15 December 2026 · Proof and Lean verification**

[Conjectures 1 and 2, MathOverflow 487169](https://mathoverflow.net/questions/487169/on-the-period-of-an-n-1an-1an-2-modulo-n) were posed by joro on 4 February 2025. The sequence is [OEIS A001040](https://oeis.org/A001040).

Let $a_0=0$, $a_1=1$, and for $k\ge1$ let
$$a_{k+1}=k a_k+a_{k-1}.$$
Write $b_k=a_{2k}$. A period modulo $N$ is a positive integer shift preserving every residue, starting at index zero.

**Theorem.** For every positive integer $N$, the least period of $a$ modulo $N$ is either $N$ or $2N$. For every odd positive integer $N$, the least period of $b$ modulo $N$ is exactly $N$.

**Stronger statement.** For every $N,t\ge1$, the shift $t$ is a period of $b$ modulo $N$ if and only if $2t$ is a period of $a$ modulo $N$.

The proof below establishes both conjectures and the stronger statement. The [prior-work review](source.md) explains why the second conjecture is the principal research claim. The separate complexity question in the post is outside these two conjectures.

## 1. Reflection gives a period

Work throughout in $\mathbb Z/N\mathbb Z$. Reflect the sequence around index $N$.

$$a_{N+i}=a_{N-i}\qquad(0\le i\le N).$$

For $i=0$ this is immediate. For $i=1$ use $a_{N+1}=N a_N+a_{N-1}$. For $1\le i<N$, the recurrence in the forward and backward directions gives

$$
\begin{aligned}
a_{N+i+1}&=i a_{N+i}+a_{N+i-1},\\
a_{N-i-1}&=i a_{N-i}+a_{N-i+1}.
\end{aligned}
$$

Induction proves the reflection. In particular $a_{2N}=0$ and $a_{2N-1}=1$, so $a_{2N+1}=1$.

Whenever a shift $s$ satisfies $s=0$ in the residue ring and $(a_s,a_{s+1})=(0,1)$, the shifted sequence has the same initial values and recurrence coefficients. Induction then gives $a_{k+s}=a_k$ for every $k\ge0$. Apply this with $s=2N$.

## 2. Every full-sequence period is a multiple of the modulus

If $s$ is a period of $a$, then $a_s=0$ and $a_{s+1}=a_{s+2}=1$. Thus
$$1=a_{s+2}=(s+1)a_{s+1}+a_s=s+1.$$
Consequently $N\mid s$. If $N$ is a period it is the least one. Otherwise the first possible multiple is $2N$, already proved to be a period. This proves Conjecture 1. Both outcomes occur. Modulo 3 the residues repeat as $0,1,1$, and modulo 2 they repeat as $0,1,1,1$.

## 3. Recover the missing odd terms

Suppose $t>0$ is a period of $b$. Set $x=2t$ and $y=a_{x+1}$. We use the integer $x$ in subscripts and its residue in equations. Since $a_0,a_2,a_4$ are $0,1,10$, we have
$$a_x=0,\qquad a_{x+2}=1,\qquad a_{x+4}=10.$$

We also have $a_{x-2}=1$. Indeed the recurrence at $2N-1$ gives $0=-1+a_{2N-2}$. The period $2N$ of $a$ and the period $t$ of $b$ give
$$a_{x-2}=a_{2N-2+x}=a_{2N-2}.$$
All indices used here are nonnegative even for $t=1$ or $N=1$.

Since $a_x=0$, the recurrence gives $a_{x-1}=a_{x+1}=y$. Applying it at $x-1$ and $x+1$ yields
$$(x-1)y=-1,\qquad (x+1)y=1.$$
Multiplying the first equation by $x+1$ and the second by $x-1$ gives the same left side, so $2x=0$. For odd $N$ this already implies $N\mid t$ since $2x=4t$.

For the stronger statement, one more even term avoids division by 2. Compute
$$10=(x+3)(x+2+y)+1.$$
Subtract twice the zero expression $(x+1)y-1$ from the right side minus 10, then add $(x-1)y+1$. The result is
$$x^2+5x=0.$$
Because $x=2t$, this left side equals $(t+2)(2x)+x$. Thus $x=0$, and $(x+1)y=1$ gives $y=1$. The restart argument of Section 1 proves that $2t$ is a period of $a$. The converse follows by restricting a shift by $2t$ to the even indices.

Taking $t=N$ gives a period of $b$. If $N$ is odd, every period $t$ of $b$ satisfies $N\mid 2t$ by Section 2 and therefore $N\mid t$. This proves Conjecture 2. The argument uses no primality assumption and covers the one-element residue ring.

## 4. A corollary using prior work

The equivalence in Section 3 also gives a formula for the sampled sequence for **all** positive $N$ when combined with [Elsner and Havens, Lemma 3](https://christopherhavens.github.io/assets/pdf/DiophantineAnalysis.pdf#page=8). For even $N$, their equations (40) and (41) give $(a_N,a_{N+1})=(0,1)$ modulo $N$ exactly when $8\mid N$, since their convergent numerator $p_j$ is $a_{j+2}$. By Sections 1 and 2 the least period of $a$ for even $N$ is therefore $N$ if $8\mid N$ and $2N$ otherwise. In either case this period is even. By Section 3 its half is the least period of $b$.

Together with the odd case this gives
$$
\operatorname{per}_N(b)=
\begin{cases}
N/2 & 8\mid N,\\
N & 8\nmid N.
\end{cases}
$$
This additional corollary uses the cited published result. The Lean proof covers Sections 1–3 in full and does not assume the published result.

## Verification

* [Exact statement](Lab/Lab/Statement.lean) and [correspondence to the post](STATEMENT.md)
* [Proof](Lab/Lab/Main.lean), including `Lab.even_period_iff` and `Lab.main_theorem`
* [Gate](runs/checks/gate.txt) · Build log · [Dependencies](runs/checks/axioms.txt) · [Independent type checks](runs/checks/verification.txt)

The checker returned **GATE PASS**. Lean reported only `propext`, `Classical.choice` and `Quot.sound` for each theorem. Lean verifies the mathematical statements. It cannot establish historical priority.

Run `./reproduce.sh` from this directory. It uses the repository's unchanged `gate.sh` through a relative symlink and checks both theorem types again with [Verify.lean](Verify.lean). This directory contains an isolated Lake project so the frozen graph statement in the repository root stays intact. It uses Lean 4.36.0 and the repository's pinned Mathlib revision. The local `runs/CURRENT` points to `runs/checks` for the gate output.
