import Lax641446.ExteriorSelection
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
---
title: A single prefix valuation from the clipped entropy estimates
type: lemma
---
Threshold the original conditional density for each prefix. Clipping loss and entropy
defect bound the weighted distance from the 2 possible values. One prefix then
satisfies all type calibrations and order comparisons simultaneously.
-/

namespace Lax641446.EntropyRounding

open Lax641446.ExteriorSelection Lax641446.FiniteWeights
noncomputable section

def mean {α : Type} [Fintype α] (P : Law α) (f : α → ℝ) := ∑ a, P.weight a * f a

def boolean (A x : ℝ) := decide (A/2 < x)

def defect (A y : ℝ) := y*Real.log (A/y)

axiom threshold_error {A x y : ℝ} (hA : 0 < A) (hy : 0 ≤ y) (hxy : y ≤ x) (hyA : y ≤ A) :
    |x-A*indicator (boolean A x)| ≤ x-y+2*defect A y

structure Profile {b : ℕ} (S : Primitive b) (ζ : ℝ) where
  prefixes : ℕ
  prefixLaw : Law (Fin prefixes)
  A : ℝ
  positive : 0 < A
  density : Fin prefixes → Predicate b → ℝ
  clipped : Fin prefixes → Predicate b → ℝ
  range : ∀ d r, 0 ≤ clipped d r ∧ clipped d r ≤ density d r ∧ clipped d r ≤ A
  loss : ℝ
  entropy : ℝ
  rate : ℝ
  order : ℝ
  clipping_loss : mean prefixLaw (fun d => mean S.mix (fun s => mean (S.law s)
    (fun r => density d r-clipped d r))) ≤ loss
  entropy_defect : mean prefixLaw (fun d => mean S.mix (fun s => mean (S.law s)
    (fun r => defect A (clipped d r)))) ≤ entropy
  types : ∀ s, mean prefixLaw (fun d => |S.mix.weight s*mean (S.law s) (density d)-S.mix.weight s*A*S.target s|) ≤ rate
  comparisons : ∀ j, mean prefixLaw (fun d => mean (S.pair j)
    (fun v => max (density d v.1-density d v.2) 0)) ≤ order
  small : (∑ s, (loss+2*entropy+rate)/(A*S.mix.weight s)) +
    (∑ j, ((loss+2*entropy)/S.mix.weight (S.left j) +
      (loss+2*entropy)/S.mix.weight (S.right j)+order)/A) < ζ

axiom common {b : ℕ} (S : Primitive b) (ζ : ℝ) (P : Profile S ζ) :
    ∃ H : Response b, S.calibrated ζ H

end
end Lax641446.EntropyRounding
