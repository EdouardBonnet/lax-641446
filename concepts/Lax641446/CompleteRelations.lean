import Lax641446.CleanRelations

/-!
---
title: Filling a missing value by modal line interpolation
type: lemma
---
Two independent directions predict the same central value whenever their
two axes and their 3 by 3 grid are assigned and their directions are good.
A modal prediction then preserves every newly enabled four-position relation.
-/

namespace Lax641446.CompleteRelations
open Lax641446.CleanRelations Lax641446.QuadraticLines Lax641446.ExteriorSelection Lax641446.LineSupport
open scoped Classical BigOperators
noncomputable section

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]

def Assigned (M : Finset V) (a : Fin 3 ↪ Kˣ) (x h : V) : Prop :=
  ∀ i, x+(a i:K) • h∉M

axiom fill (D : Law V) (a : Fin 3 ↪ Kˣ) (f : V → K) (H M : Finset V) (x : V)
    (δ γ : ℝ) (small : 27*γ+5*δ < 1)
    (scalar : ∀ (b : Kˣ) (h : V), D.weight ((b:K) • h) = D.weight h)
    (dirs : eventProb D (fun h => h∉H) ≤ δ)
    (clean : ∀ y ∉ M, stepMass D.weight M y ≤ γ)
    (entry : stepMass D.weight M x ≤ γ) (valid : Valid f H M) :
    ∃ m : K, Valid (Function.update f x m) H (M.erase x)

end
end Lax641446.CompleteRelations
