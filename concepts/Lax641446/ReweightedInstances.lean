import Lax641446.Clusters

/-!
---
title: Reweighted uniform sparsest-cut instances
type: lemma
---
For each fixed integer $h\ge1$, a polynomial-time reduction gives a unit-demand rational graph on $n\ge2$ vertices of total weight bounded by $W(h)$. Satisfiable instances have a cut of weight at most 1 with at least $n/40000$ vertices on each side. In unsatisfiable instances every cut separating $D$ pairs has weight at least $hD/n^2$. This is Lemma 3.
-/

namespace Lax641446.ReweightedInstances

open Lax641446.FiniteCuts Lax641446.GapReduction Lax641446.Clusters

def Yes (G : Graph) : Prop := ∃ S, Balanced S ∧ G.cutCapacity S ≤ 1

def No (h : ℕ) (G : Graph) : Prop :=
  ∀ S, (h : ℚ) * demand S / (G.n : ℚ)^2 ≤ G.cutCapacity S

axiom reduction (h : ℕ) (hh : 0 < h) :
  ∃ (W : ℚ) (J : Formula → Graph), Polytime encodeFormula encodeGraph J ∧
    ∀ F, totalWeight (J F) ≤ W ∧ (Satisfiable F → Yes (J F)) ∧ (¬ Satisfiable F → No h (J F))

end Lax641446.ReweightedInstances
