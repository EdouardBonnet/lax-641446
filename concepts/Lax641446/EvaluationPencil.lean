import Lax641446.FiniteWeights
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
---
title: Normalizing evaluation columns to a quadratic pencil
type: lemma
---
An evaluation space of dimension at least d supplies d functions whose
values include all d standard columns. Every quadratic evaluation of the
resulting pencil is a linear combination of coordinatewise products of
two evaluated functions.
-/

namespace Lax641446.EvaluationPencil
open Lax641446.FiniteWeights
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K] {m : ℕ}

def squareSpace (L : Submodule K (Fin m → K)) := Submodule.span K {w | ∃ f∈L, ∃ g∈L, w=f*g}

axiom normalize (L : Submodule K (Fin m → K)) (d : ℕ) (room : d ≤ Module.finrank K L) :
    ∃ (f : Fin d → L) (atPoint : Fin d → Fin m), ∀ i k, (f i:Fin m → K) (atPoint k) = if i=k then 1 else 0

/-- The norm polynomial counts vanishing branches above each base value with multiplicity. -/
def NormControl (L : Submodule K (Fin m → K)) (rate : ℝ) : Prop :=
  ∃ base : Fin m → K, ∀ g ∈ squareSpace L, g ≠ 0 → ∃ p : Polynomial K, p ≠ 0 ∧
    (p.natDegree:ℝ) ≤ rate*m ∧ ∀ a : K,
    ((Finset.univ.filter (fun j => g j = 0)).val.map base).count a ≤ p.rootMultiplicity a

axiom zero_fraction (L : Submodule K (Fin m → K)) (rate : ℝ) (norms : NormControl L rate)
    (g : Fin m → K) (belongs : g∈squareSpace L) (nz : g≠0) : (𝔼 j, indicator (decide (g j=0))) ≤ rate

end
end Lax641446.EvaluationPencil
