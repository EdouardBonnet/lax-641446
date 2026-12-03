import Lax641446.LineSupport
import Lax641446.ExteriorSelection

/-!
---
title: Closing and peeling the exceptional set for quadratic line correction
type: lemma
---
Beginning with a set of density at most δ, add points with entry probability
at least γ. The internal-edge bound prevents the set from doubling. Every
remaining nonempty subset of the enlarged set also contains a point with low
entry probability, allowing the subsequent interpolation procedure to fill it.
-/

namespace Lax641446.CleanSets
open Lax641446.LineSupport Lax641446.ExteriorSelection
noncomputable section

axiom close {V : Type} [AddCommGroup V] [Fintype V] (D : Law V)
    (δ μ γ : ℝ) (hγ : 0 < γ) (small : 2*δ+μ < γ/2) (mix : InternalEdgeBound D.weight μ)
    (s₀ : Finset V) (rare : density s₀ ≤ δ) :
    ∃ s : Finset V, s₀ ⊆ s ∧ density s ≤ 2*δ ∧ ∀ x ∉ s, stepMass D.weight s x < γ

axiom peel {V : Type} [AddCommGroup V] [Fintype V] (D : Law V)
    (μ γ : ℝ) (mix : InternalEdgeBound D.weight μ) (s : Finset V) (hs : s.Nonempty)
    (small : density s + μ ≤ γ) : ∃ x ∈ s, stepMass D.weight s x ≤ γ

end
end Lax641446.CleanSets
