import Lax641446.QuadraticLines
import Lax641446.CleanSets

/-!
---
title: Quadratic relations on the complement of the exceptional set
type: lemma
---
Markov's inequality selects common directions and clean bases. If a relation
fails on 4 clean positions, its translates usually fail too. The internal-edge
estimate excludes such a set of failing relations.
-/

namespace Lax641446.CleanRelations
open Lax641446.QuadraticLines Lax641446.MaskedParity Lax641446.ExteriorSelection
open Lax641446.EntropyRounding Lax641446.LineSupport
open scoped Classical BigOperators
noncomputable section

def eventProb {A : Type} [Fintype A] (D : Law A) (p : A → Prop) : ℝ :=
  mean D (fun a => if p a then 1 else 0)

def selected {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    (f : V → K) (δ : ℝ) : Finset V :=
  Finset.univ.filter (fun h => density (Finset.univ.filter (fun x => ¬Line f x h)) ≤ δ)

def failure {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    (D : Law V) (f : V → K) := 𝔼 x, eventProb D (fun h => ¬Line f x h)

axiom clean {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
    (D : Law V) (f : V → K) (δ μ γ : ℝ) (pos : 0 < δ) (hγ : 0 < γ)
    (small : 2*δ+μ < γ/2) (margin : δ+μ < 1-4*γ-4*δ-2/(Fintype.card Kˣ:ℝ))
    (scalar : ∀ (a : Kˣ) (h : V), D.weight ((a:K) • h) = D.weight h)
    (mix : InternalEdgeBound D.weight μ) (rare : failure D f ≤ δ^2) :
    (∀ (a : Kˣ) (h : V), (a:K) • h ∈ selected f δ ↔ h ∈ selected f δ) ∧
    eventProb D (fun h => h ∉ selected f δ) ≤ δ ∧
    ∃ M : Finset V, density M ≤ 2*δ ∧ (∀ x ∉ M, stepMass D.weight M x ≤ γ) ∧ Valid f (selected f δ) M

end
end Lax641446.CleanRelations
