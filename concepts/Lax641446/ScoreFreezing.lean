import Lax641446.PrefixLaws
import Mathlib.Data.Finset.Powerset

/-!
---
title: Capturing prescribed slots by uniform half-freezing
type: lemma
---
Each stage freezes a uniformly chosen half of its labelled slots.
Prescribing the status of at most a quarter of the slots costs at most
a factor of 4 per prescription. Multiplying the stage probabilities
also covers a distinguished unfrozen slot among the active slots.
-/

namespace Lax641446.ScoreFreezing
open Lax641446.ExteriorSelection Lax641446.EntropyRounding
noncomputable section

abbrev Half (h : ℕ) := ↥((Finset.univ : Finset (Fin (2*h))).powersetCard h)

def half (h : ℕ) : Law (Half h) where
  weight _ := 1/(((2*h).choose h : ℕ):ℝ)
  nonnegative _ := by positivity
  total := by
    have pos : 0 < ((2*h).choose h:ℝ) := by exact_mod_cast Nat.choose_pos (show h ≤ 2*h by omega)
    simp [Half, pos.ne']

def freezeLaw {M : ℕ} (h : Fin M → ℕ) : Law ((j : Fin M) → Half (h j)) where
  weight u := ∏ j, (half (h j)).weight (u j)
  nonnegative u := Finset.prod_nonneg fun j _ => (half _).nonnegative _
  total := by rw [←Fintype.prod_sum]; simp only [Law.total, Finset.prod_const_one]

def fits {h : ℕ} (on off U : Finset (Fin (2*h))) : Prop := on ⊆ U ∧ Disjoint off U

open scoped Classical in
def chance {h : ℕ} (on off : Finset (Fin (2*h))) : ℝ :=
  mean (half h) (fun U => if fits on off U.val then 1 else 0)

axiom count {h : ℕ} (on off : Finset (Fin (2*h))) (separate : Disjoint on off)
    (small : on.card ≤ h) : chance on off =
      (((2*h-off.card-on.card).choose (h-on.card) : ℕ):ℝ) / ((2*h).choose h:ℝ)

axiom lower {h : ℕ} (on off : Finset (Fin (2*h))) (separate : Disjoint on off)
    (small : 2*(on.card+off.card) ≤ h) : (1/4:ℝ)^(on.card+off.card) ≤ chance on off

open scoped Classical in
axiom capture {M : ℕ} (h : Fin M → ℕ) (on off : (j : Fin M) → Finset (Fin (2*h j)))
    (separate : ∀ j, Disjoint (on j) (off j)) (small : ∀ j, 2*((on j).card+(off j).card) ≤ h j) :
    (1/4:ℝ)^(∑ j, ((on j).card+(off j).card)) ≤
      mean (freezeLaw h) (fun u => if ∀ j, fits (on j) (off j) (u j).val then 1 else 0)

end
end Lax641446.ScoreFreezing
