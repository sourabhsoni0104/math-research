# Lean verification guide

This is a partial formalization. Start with [Main.lean](Main.lean) for the construction and [Consequences.lean](Consequences.lean) for the precise hypotheses on the three conjectures. The [audit](../AUDIT.md) connects them on paper and describes what is still open in Lean.

## Reproduce

Lean 4.36.0 and mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned. From this directory, on a machine with Elan, Git and network access, prepare the dependencies and run the check.

```sh
lake update
lake exe cache get
sh check.sh
```

With an existing matching mathlib build, use the directory containing mathlib and its sibling packages.

```sh
MATHLIB_PACKAGES=/absolute/path/to/.lake/packages sh check.sh
```

The verification recorded in [check.log](check.log) used the second method. The script checks mathlib's Git revision and builds each local module into a fresh temporary directory, treating warnings as errors. It prints the axioms for the main theorems. Reading the theorem statements is essential because hypotheses are arguments, and do not appear in the list of axioms.

## Reading order

| File | Result to inspect |
|---|---|
| [Networks](Networks.lean) | Conditional-count recurrence, ratios, and the vanishing palette factor |
| [RealGrowth](RealGrowth.lean) | Growth on the difficult real interval from the path, parallel and series rules |
| [Phase](Phase.lean) | Explicit phase bound and shifted path growth at every nonreal input |
| [Dominance](Dominance.lean) | Tie breaking, asymptotic dominance and a negative value on the support of a functional |
| [Cone](Cone.lean) | Separation and rational coordinates give additive inverses after clearing denominators |
| [Multiplicities](Multiplicities.lean) | Exact inverses, monic-polynomial argument, and a common shift budget |
| [Assembly](Assembly.lean) | Finite list of words satisfying the palette identity |
| [Main](Main.lean) | Abstract construction from embedding, growth and realization hypotheses |
| [Consequences](Consequences.lean) | Translation, multiplication and powers with explicit classification hypotheses |
