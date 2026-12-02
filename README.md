# Constant-factor hardness of uniform sparsest cut

This local Lax submission contains OpenAI’s manuscript of September 24, 2026 and the part of its Lean development relevant to the hardness proof. The manuscript and adapted Lean sources are from revision `3344da59991ed94f9ba711217b29c1d760badfa6` of `openai/math`, under Apache-2.0. The port splits definitions, statements and proofs into archive modules. The representative-gap deduction, star-edge accounting and bounded-total-weight reweighting are new to this submission. [Upstream manuscript and sources](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Constant-factor-hardness-of-uniform-sparsest-cut-September-24-2026)

## Certificate search, December 2, 2026

OpenAI’s family 117 comparator names `OAI.UniformSparsestCut.mainGap`. That theorem lower-bounds the Goemans–Linial relaxation gap along a sequence of graph sizes. The hardness manuscript has its own auxiliary files for finite graphs, finite Boolean laws, normalization, replication, variance transfer, numerical estimates and rational comparison of an approximate answer. The last comparison assumes the positive and negative cut bounds. The family scope note, comparator, public Lean code search and Lax catalogue yielded no end-to-end Lean certificate for the 3-CNF hardness reduction or for Bonnet’s width theorem. [Scope note](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/117.md) · [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniformSparsestCut.json) · [Gap definitions and decision lemma](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SparsestCut/GapReduction.lean) · [Lax catalogue searched](https://github.com/lax-archive/lax-database/tree/df39f65ab62ee5527bb39afc7adabdfe39243cba)

## Proof status

`Lax641446.CompiledInstances.score_experiments` is the open input. For a 3-CNF formula it must produce the demand and comparison experiments, prove their truth-score and soundness inequalities, and supply polynomial-time writers for their encoded outputs. [Open statement](concepts/Lax641446/CompiledInstances.lean)

Section 3 has Lean proofs of the support-density gap for a field function on lines and of the mask calculation. The latter gives the explicit mask ratio, its bijection onto the multiplicative group with 2 values deleted, and the squared-norm estimate for the remaining translations. [Line support](proofs/Lax641446Proofs/LineSupport.lean) · [Mask calculation](proofs/Lax641446Proofs/MaskMixing.lean)

For fixed numerical patterns the port rounds their conditional masses to a common rational denominator. Averaging over discrete seeds bounds the total rounding error. Every positive retained demand is at least the smallest positive seed probability divided by that denominator. These estimates give the population sizes used in the cut proof. The Lean argument uses fixed rational tables for each approximation factor. The manuscript also describes an algorithm for finding a sufficient mesh by subdivision. [Rational table bounds](proofs/Lax641446Proofs/RationalTables.lean)

The port builds the actual rational graph from the two finite experiments. It sums both orientations of off-diagonal comparisons, computes the block sizes and representatives, and wires tethers with the rational normalized weights. It proves that the total intercluster capacity exceeds the comparison mass by at most $3/2$ and derives the positive profile and negative soundness model on these vertices. [Numbering and matrix lifting](proofs/Lax641446Proofs/KeyExpansion.lean) · [Graph construction and bounds](proofs/Lax641446Proofs/ScoreTables.lean)

Both truth-score tails survive normalization and integer replication. Averaging threshold cuts then gives a balanced union of clusters of capacity at most 22. In a negative instance, each union of clusters induces a coloring of the same key system. The representative capacities dominate its raw cost, the tether contribution equals its weighted disagreement times $2\kappa$, and the variance estimates give the strict cut bound. [Threshold proof](proofs/Lax641446Proofs/ThresholdCuts.lean) · [Representative and tether calculation](proofs/Lax641446Proofs/KeyGraphs.lean)

Two deductions use this representative gap.

- `Lax641446.UniformHardness.hardness` gives OpenAI’s strict gap at every real factor greater than 1.
- `Lax641446.ReweightedInstances.reduction` gives Lemma 3 of Bonnet’s manuscript, including the $1/40000$ balance and a total weight bound of $W/22+h$, where $W$ bounds intercluster capacity at gap $22h$. The sibling width submission imports this theorem. The port appends its statement and proof after the references in OpenAI’s paper. [Supplement](paper/sections/lax-supplement.tex) · [Lean proof](proofs/Lax641446Proofs/ReweightedInstances.lean)

Run `lax build . --replay` in this directory.
