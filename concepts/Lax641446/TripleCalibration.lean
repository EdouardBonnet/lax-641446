import Lax641446.FourCalibration
import Lax641446.SignedRectangles

/-!
---
title: Calibrating sum signs on the two base-sign classes
type: lemma
---
The 3 literals on two bits and their sum have a uniform even target.
If most base questions are tags, the match and complement comparisons
force agreement of both sum-literal answers within each base-sign class.
-/

namespace Lax641446.TripleCalibration

open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.FiniteWeights
open Lax641446.PrefixLaws Lax641446.TagDichotomy Lax641446.FourCalibration
open scoped Classical BigOperators
noncomputable section

abbrev Sample (q : ℕ) := (Fin q × Fin q) × (Bool × Bool)

def indices (q : ℕ) (hq : 0 < q) := uniform (Fin q) ⟨⟨0,hq⟩⟩

def draws (q : ℕ) (hq : 0 < q) := joint (joint (indices q hq) (indices q hq))
  (joint (uniform Bool inferInstance) (uniform Bool inferInstance))

def bits (a : Bool × Bool) := ![a.1,a.2,a.1 ^^ a.2]

def lit {b q : ℕ} (L : Fin q → Bool → Predicate b) (Y : Fin q → Fin q → Bool → Predicate b)
    (x : Fin q × Fin q) : Fin 3 → Bool → Predicate b := ![L x.1,L x.2,Y x.1 x.2]

def choose {b q : ℕ} (L : Fin q → Bool → Predicate b) (Y : Fin q → Fin q → Bool → Predicate b)
    (sg : Bool) (i : Fin 3) (x : Sample q) := lit L Y x.1 i (if sg then bits x.2 i else !(bits x.2 i))

def hit {b q : ℕ} (L : Fin q → Bool → Predicate b) (Y : Fin q → Fin q → Bool → Predicate b)
    (sg : Bool) (x : Sample q) : Predicate b :=
  let m := conjunction (fun i : Fin 3 => choose L Y true i x)
  if sg then m else fun a => !(m a)

def comparison {b q : ℕ} (L : Fin q → Bool → Predicate b) (Y : Fin q → Fin q → Bool → Predicate b)
    (sg : Bool) (i : Fin 3) (x : Sample q) :=
  if sg then (hit L Y sg x,choose L Y sg i x) else (choose L Y sg i x,hit L Y sg x)

structure Laws {b q : ℕ} (S : Primitive b) (L : Fin q → Bool → Predicate b)
    (Y : Fin q → Fin q → Bool → Predicate b) where
  nonempty : 0 < q
  eventType : Bool → Fin S.types
  eventTarget : ∀ sg, S.target (eventType sg) = if sg then 1/4 else 3/4
  eventLaw : ∀ sg, S.law (eventType sg) = mapLaw (draws q nonempty) (hit L Y sg)
  via : Bool → Fin 3 → Fin S.orders
  pairLaw : ∀ sg i, S.pair (via sg i) = mapLaw (draws q nonempty) (comparison L Y sg i)

def classMiss {q : ℕ} (base : Fin q → Bool) (sum : Fin q → Fin q → Bool → Bool) (sg : Bool) :=
  SignedRectangles.pair fun i j =>
    indicator (decide (base i=sg ∧ base j=sg ∧ ∃ a, sum i j a ≠ sg))

axiom same_class {b q : ℕ} (S : Primitive b) (D : Four q) (L : Fin q → Bool → Predicate b)
    (Y : Fin q → Fin q → Bool → Predicate b) (base : FourCalibration.Laws S D L) (T : Laws S L Y)
    (H : Response b) (ζ e : ℝ) (cal : S.calibrated ζ H)
    (most : 1-tagFraction (fun i a => H (L i a)) ≤ e) (small : e+2*ζ ≤ 1/2) (sg : Bool) :
    let B := fun i => H (L i false)
    let F := fun i j a => H (Y i j a)
    1/4 ≤ SignedRectangles.classMass B sg ∧ classMiss B F sg ≤ 2*(3*e+6*ζ)

end
end Lax641446.TripleCalibration
