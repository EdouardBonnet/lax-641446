import Lax641446.ExteriorSelection
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
---
title: The tag–dictator dichotomy for four even targets
type: lemma
---
The targets are uniform on the 8 even binary vectors. A mixed tag–dictator pair
forces an unbiased four-sign product. Literal correlations and the probabilities
of the 2 constant sign vectors force almost all or almost none of the questions to be tags.
-/

namespace Lax641446.TagDichotomy

open Lax641446.ExteriorSelection Lax641446.FiniteWeights
open scoped BigOperators
noncomputable section

abbrev EvenTargets := Bool × Bool × Bool

def answers (F : Fin 4 → Bool → Bool) (t : EvenTargets) : Fin 4 → Bool :=
  ![F 0 t.1, F 1 t.2.1, F 2 t.2.2, F 3 (t.1 ^^ (t.2.1 ^^ t.2.2))]

def isTag (f : Bool → Bool) := decide (f false = f true)

def signed (v : Bool) : ℝ := if v then 1 else -1

def odd (f : Fin 4 → Bool) := f 0 ^^ (f 1 ^^ (f 2 ^^ f 3))

def all (s : Bool) (f : Fin 4 → Bool) := decide (∀ i, f i = s)

structure Four (q : ℕ) where
  seeds : ℕ
  law : Law (Fin seeds)
  query : Fin seeds → Fin 4 → Fin q

namespace Four
variable {q : ℕ} (D : Four q)

def average (f : Fin D.seeds → EvenTargets → ℝ) : ℝ :=
  ∑ e, D.law.weight e*(𝔼 t, f e t)

def run (L : Fin q → Bool → Bool) (f : (Fin 4 → Bool) → ℝ) : ℝ :=
  D.average (fun e t => f (answers (fun i => L (D.query e i)) t))

def Evidence (L : Fin q → Bool → Bool) (δ mix ζ : ℝ) : Prop :=
  (∀ s, 1/8-5*ζ ≤ D.run L (fun v => indicator (all s v))) ∧
  (∀ i j : Fin 4, i ≠ j → D.run L (fun v => signed (v i)*signed (v j)) ≤ 4*ζ^2+mix*δ) ∧
  δ*(1-δ)-mix*δ ≤ D.average (fun e _ => indicator (isTag (L (D.query e 0)) && !(isTag (L (D.query e 1)))))

end Four

axiom negative_product {q : ℕ} (D : Four q) (L : Fin q → Bool → Bool) (δ mix ζ : ℝ)
    (hζ₀ : 0 ≤ ζ) (hζ : ζ ≤ 1) (evidence : D.Evidence L δ mix ζ) :
    D.run L (fun f => indicator (odd f)) ≤ 3*mix*δ+52*ζ

axiom dichotomy {q : ℕ} (D : Four q) (L : Fin q → Bool → Bool) (δ mix ζ : ℝ)
    (hδ : 0 ≤ δ) (hmix : mix ≤ 1/28) (hζ₀ : 0 ≤ ζ) (hζ : ζ ≤ 1) (evidence : D.Evidence L δ mix ζ) :
    δ ≤ 416*ζ ∨ 1-δ ≤ 7*mix+208*ζ

end
end Lax641446.TagDichotomy
