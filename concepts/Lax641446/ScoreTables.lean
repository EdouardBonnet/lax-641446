import Lax641446.KeyExpansion
import Lax641446.RationalTables

/-!
---
title: The finite graph of a pair of score experiments
type: construction
---
The demand experiment produces keys and the comparison experiment produces ordered pairs of keys.
Round their conditional tables, normalize the retained mass, and number each key's copies
consecutively. Only the representatives receive comparison capacity and tethers.
-/

namespace Lax641446.ScoreTables

open Lax641446.FiniteCuts Lax641446.Clusters Lax641446.FiniteWeights Lax641446.RationalTables
open Lax641446.ThresholdCuts Lax641446.KeyGraphs Lax641446.KeyExpansion
open Lax641446.WeightReplication Lax641446.WeightNormalization

structure Tables where
  keys : ℕ
  two : 2 ≤ keys
  demand : Experiment keys
  comparison : Experiment (keys*keys)
  norm : total demand.law = 1
  seedScale : ℕ
  positive : 0 < seedScale
  seeds : ∀ s, 0 < demand.seed s → 1/(seedScale : ℚ) ≤ demand.seed s

noncomputable section
open scoped Classical
namespace Tables
variable (T : Tables)

def multiplier (κ : ℕ) := (4*κ+1)*T.keys + T.seedScale*T.demand.denominator (10^6) + 1

def retained (i : Fin T.keys) : ℚ := T.demand.lower (10^6) i / ∑ j, T.demand.lower (10^6) j

def blocks (κ : ℕ) : Blocks where
  keys := T.keys
  two_keys := T.two
  count i := copies (T.multiplier κ) (T.retained i)
  positive i := by
    unfold copies
    split
    · exact Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.zero_lt_succ _)) ‹_›)
    · decide

def auxiliary (κ : ℕ) (i : Fin T.keys) : ℚ := if T.retained i = 0 then
    ((T.blocks κ).count i : ℚ) / (T.blocks κ).order else 0

def tether (κ : ℕ) (i j : Fin T.keys) : ℚ :=
  2*κ*(T.auxiliary κ i*T.retained j + T.auxiliary κ j*T.retained i)

def combine {A : Type} [AddMonoid A] (x : Fin (T.keys*T.keys) → A) (i j : Fin T.keys) : A :=
  if i = j then 0 else x (finProdFinEquiv (i,j)) + x (finProdFinEquiv (j,i))

def raw := T.combine T.comparison.law

def upper := T.combine (T.comparison.upper 1)

private theorem push_nonneg {n : ℕ} (X : Experiment n) (f : Fin X.seeds → Fin X.slots → ℚ)
    (hf : ∀ s j, 0 ≤ f s j) (i : Fin n) : 0 ≤ push X.seed f X.key i := by
  apply Finset.sum_nonneg
  intro s _
  apply mul_nonneg (X.seed_nonneg s)
  apply Finset.sum_nonneg
  intro j _
  split <;> first | exact hf s j | exact le_rfl

theorem retained_nonneg (i : Fin T.keys) : 0 ≤ T.retained i := by
  have h (j : Fin T.keys) : 0 ≤ T.demand.lower (10^6) j := by
    apply push_nonneg
    intro _ _
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact div_nonneg (h i) (Finset.sum_nonneg fun j _ => h j)

theorem law_nonneg {n : ℕ} (X : Experiment n) (i : Fin n) : 0 ≤ X.law i := by
  unfold Experiment.law push
  apply Finset.sum_nonneg
  intro s _
  apply mul_nonneg (show (0:ℝ) ≤ X.seed s by exact_mod_cast X.seed_nonneg s)
  apply Finset.sum_nonneg
  intro j _
  split <;> first | apply X.entry_nonneg | exact le_rfl

theorem upper_nonneg (i j : Fin T.keys) : 0 ≤ T.upper i j := by
  have h (t : Fin (T.keys*T.keys)) : 0 ≤ T.comparison.upper 1 t := by
    apply push_nonneg
    intro _ _
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold upper combine
  split <;> first | exact le_rfl | exact add_nonneg (h _) (h _)

def core (κ : ℕ) : Core := (T.blocks κ).core (fun i j => T.upper i j + T.tether κ i j)
  (fun (i j : Fin T.keys) => by
    have aux (v : Fin T.keys) : 0 ≤ T.auxiliary κ v := by unfold auxiliary; split <;> positivity
    exact add_nonneg (T.upper_nonneg _ _) (mul_nonneg (by positivity) (add_nonneg
      (mul_nonneg (aux i) (T.retained_nonneg j)) (mul_nonneg (aux j) (T.retained_nonneg i)))))
  (fun (i j : Fin T.keys) => by
    by_cases eq : i = j
    · subst j; rfl
    · simp [upper,combine,tether,eq,Ne.symm eq,add_comm])
  (fun (i : Fin T.keys) => by by_cases z : T.retained i = 0 <;> simp [upper,combine,tether,auxiliary,z])

/-- Positivity and soundness before the keys are replaced by vertices. -/
def Yes : Prop := ∃ y : Fin T.keys → ℝ,
  (1/10000 ≤ ∑ i ∈ tail y (fun z => 1/8 ≤ z), T.demand.law i) ∧
  (1/10000 ≤ ∑ i ∈ tail y (fun z => z ≤ -(1/8)), T.demand.law i) ∧
  matrixTotal (fun i j => T.raw i j * |y i-y j|) ≤ 5

def No (κ : ℕ) : Prop := ∀ h, 0 < variance T.demand.law h →
  100*κ*variance T.demand.law h < keyCut T.raw h

axiom profile (κ : ℕ) (hk : 0 < κ) (truth : T.Yes) : Nonempty (Profile (T.core κ))
axiom sound_model (κ : ℕ) (negative : T.No κ) : Nonempty (SoundModel (T.core κ) κ)
axiom weight_bound (κ : ℕ) (hk : 0 < κ) : (totalWeight (T.core κ).graph : ℝ) ≤
  total T.comparison.law + 3/2

end Tables
end
end Lax641446.ScoreTables
