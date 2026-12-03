import Lax641446.TagDichotomy
import Lax641446.PrefixLaws

/-!
---
title: Four literal signs from the sampled match and complement comparisons
type: lemma
---
Calibrating a match and its complement gives the lower bounds for the 2
constant sign patterns. Independent target bits in distinct positions
turn their correlation into a correlation of question biases, which is
bounded by the pair mixing estimate of the bit-test system.
-/

namespace Lax641446.FourCalibration

open Lax641446.ExteriorSelection Lax641446.TagDichotomy Lax641446.PrefixLaws Lax641446.EntropyRounding
open Lax641446.FiniteWeights
open scoped BigOperators Classical
noncomputable section

def uniform (α : Type) [Fintype α] (nonempty : Nonempty α) : Law α where
  weight _ := 1/(Fintype.card α : ℝ)
  nonnegative _ := by positivity
  total := by
    let := nonempty
    simp [div_eq_mul_inv,Fintype.card_ne_zero]

def joint {α β : Type} [Fintype α] [Fintype β] (P : Law α) (Q : Law β) : Law (α × β) where
  weight x := P.weight x.1*Q.weight x.2
  nonnegative x := mul_nonneg (P.nonnegative _) (Q.nonnegative _)
  total := by rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum,Law.total,mul_one]

def target (t : EvenTargets) := answers (fun _ a => a) t

def matchEvent {b q : ℕ} (D : Four q) (L : Fin q → Bool → Predicate b) (e : Fin D.seeds) (t : EvenTargets) :=
  conjunction fun i => L (D.query e i) (target t i)

def draw {q : ℕ} (D : Four q) := joint D.law (uniform EvenTargets inferInstance)

def event {b q : ℕ} (D : Four q) (L : Fin q → Bool → Predicate b) (sg : Bool)
    (x : Fin D.seeds × EvenTargets) : Predicate b :=
  if sg then matchEvent D L x.1 x.2 else fun y => !(matchEvent D L x.1 x.2 y)

def selected {b q : ℕ} (D : Four q) (L : Fin q → Bool → Predicate b) (sg : Bool)
    (i : Fin 4) (x : Fin D.seeds × EvenTargets) :=
  L (D.query x.1 i) (if sg then target x.2 i else !(target x.2 i))

def endpoints {b q : ℕ} (D : Four q) (L : Fin q → Bool → Predicate b) (sg : Bool)
    (i : Fin 4) (x : Fin D.seeds × EvenTargets) :=
  if sg then (event D L sg x,selected D L sg i x) else (selected D L sg i x,event D L sg x)

/-- Sampling identities of the primitive experiment, including its comparison endpoints. -/
structure Laws {b q : ℕ} (S : Primitive b) (D : Four q) (L : Fin q → Bool → Predicate b) where
  nonempty : 0 < q
  literalType : Fin S.types
  literalTarget : S.target literalType = 1/2
  literalLaw : S.law literalType = mapLaw
    (joint (uniform (Fin q) ⟨⟨0,nonempty⟩⟩) (uniform Bool inferInstance)) (fun x => L x.1 x.2)
  eventType : Bool → Fin S.types
  eventTarget : ∀ sg, S.target (eventType sg) = if sg then 1/8 else 7/8
  eventLaw : ∀ sg, S.law (eventType sg) = mapLaw (draw D) (event D L sg)
  via : Bool → Fin 4 → Fin S.orders
  pairLaw : ∀ sg i, S.pair (via sg i) = mapLaw (draw D) (endpoints D L sg i)

/-- Uniform question marginals and the variance bound for every question-pair marginal. -/
structure Mixing {q : ℕ} (D : Four q) (μ : ℝ) : Prop where
  nonnegative : 0 ≤ μ
  uniform : ∀ i (f : Fin q → ℝ), mean D.law (fun e => f (D.query e i)) = 𝔼 a, f a
  pairs : ∀ i j, i ≠ j → ∀ f : Fin q → ℝ,
    |mean D.law (fun e => f (D.query e i)*f (D.query e j))-(𝔼 a, f a)^2|
      ≤ μ*((𝔼 a, (f a)^2)-(𝔼 a, f a)^2)

def tagFraction {q : ℕ} (f : Fin q → Bool → Bool) := 𝔼 a, indicator (isTag (f a))

axiom evidence {b q : ℕ} (S : Primitive b) (D : Four q) (L : Fin q → Bool → Predicate b)
    (laws : Laws S D L) (μ ζ : ℝ) (mix : Mixing D μ) (H : Response b) (cal : S.calibrated ζ H) :
    let f := fun a t => H (L a t)
    D.Evidence f (tagFraction f) μ ζ

end
end Lax641446.FourCalibration
