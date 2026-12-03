import Lax641446.RoundedScores
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
---
title: Selecting a common response to conjunctions
type: proposition
---
Vertical, ordered, and signal estimates are measured at the same exterior and random
threshold. Discarding exteriors with large total error leaves a response that satisfies
every pattern and order bound at once. The loss is proportional to the cut variance.
-/

namespace Lax641446.ExteriorSelection

open Lax641446.RoundedScores Lax641446.FiniteWeights MeasureTheory
open scoped Classical
noncomputable section

abbrev Predicate (b : ℕ) := Assignment b → Bool
abbrev Response (b : ℕ) := Predicate b → Bool

structure Law (α : Type) [Fintype α] where
  weight : α → ℝ
  nonnegative : ∀ a, 0 ≤ weight a
  total : ∑ a, weight a = 1

structure Primitive (b : ℕ) where
  types : ℕ
  mix : Law (Fin types)
  positive : ∀ i, 0 < mix.weight i
  law : Fin types → Law (Predicate b)
  target : Fin types → ℝ
  range : ∀ i, 0 ≤ target i ∧ target i ≤ 1
  orders : ℕ
  left : Fin orders → Fin types
  right : Fin orders → Fin types
  pair : Fin orders → Law (Predicate b × Predicate b)
  fst_law : ∀ j r, ∑ r', (pair j).weight (r,r') = (law (left j)).weight r
  snd_law : ∀ j r', ∑ r, (pair j).weight (r,r') = (law (right j)).weight r'
  inclusion : ∀ j r r', 0 < (pair j).weight (r,r') → ∀ x, r x = true → r' x = true

namespace Primitive
variable {b : ℕ} (S : Primitive b)

def mixture (r : Predicate b) : ℝ := ∑ i, S.mix.weight i*(S.law i).weight r

def honest : ℝ := ∑ i, S.mix.weight i*S.target i

def calibrated (ζ : ℝ) (H : Response b) : Prop :=
  (∀ i, |mass (S.law i).weight H-S.target i| < ζ) ∧
  ∀ j, (∑ v, (S.pair j).weight v * indicator (H v.1 && !(H v.2))) < ζ

end Primitive

def conjunction {t b : ℕ} (r : Fin t → Predicate b) : Predicate b :=
  fun x => decide (∀ i, r i x = true)

def productMass {t b : ℕ} (w : Fin t → Predicate b → ℝ) (W : Response b) : ℝ :=
  ∑ r : Fin t → Predicate b, (∏ i, w i (r i)) * indicator (W (conjunction r))

/-- A list of primitive laws and its fixed repetition parameters. The conjunction
length is one plus the number of unchanged coordinates in a lifted comparison. -/
structure Tests (b : ℕ) where
  system : Primitive b
  context : ℕ
  lower : ℝ
  upper : ℝ
  bound : ℝ
  error : ℝ
  tolerance : ℝ
  lower_pos : 0 < lower
  upper_nonneg : 0 ≤ upper
  error_pos : 0 < error
  honest_pos : 0 < system.honest

namespace Tests
variable {b : ℕ} (M : Tests b)

def p := M.system.honest^(M.context+1)

def iid (W : Response b) := productMass (t:=M.context+1) (fun _ => M.system.mixture) W

def expected (s : Fin (M.context+1) → Fin M.system.types) := ∏ i, M.system.target (s i)

def pattern (s : Fin (M.context+1) → Fin M.system.types) (W : Response b) :=
  productMass (fun i => (M.system.law (s i)).weight) W

def violation (j : Fin M.system.orders) (s : Fin M.context → Fin M.system.types) (W : Response b) : ℝ :=
  ∑ v : Predicate b × Predicate b, (M.system.pair j).weight v *
    ∑ r : Fin M.context → Predicate b, (∏ i, (M.system.law (s i)).weight (r i)) *
      indicator (W (conjunction (Fin.cons v.1 r)) && !(W (conjunction (Fin.cons v.2 r))))

def accepts (v : ℝ) (W : Response b) : Prop :=
  0 < v ∧ v ≤ M.bound ∧ M.lower*v*M.p ≤ M.iid W ∧
  (∀ s, M.pattern s W ≤ v*(M.upper*M.expected s+M.error)) ∧
  ∀ j s, M.violation j s W ≤ M.error*v

end Tests

/-- The estimates after the uniform threshold is drawn. The random point contains
the exterior and its threshold. The error bounds hold simultaneously for all laws. -/
structure Exterior {b : ℕ} (M : Tests b) (T ν : ℝ) (Ω : Type) [MeasurableSpace Ω] where
  law : Measure Ω
  probability : IsProbabilityMeasure law
  v : Ω → ℝ
  error : Ω → ℝ
  W : Ω → Response b
  v_nonneg : ∀ x, 0 ≤ v x
  error_nonneg : ∀ x, 0 ≤ error x
  v_integrable : Integrable v law
  error_integrable : Integrable error law
  lowerSignal : Ω → ℝ
  signal_le : ∀ x, lowerSignal x ≤ if v x ≤ M.bound then M.iid (W x) else 0
  signal_integrable : Integrable lowerSignal law
  v_mean : (∫ x, v x ∂law) ≤ (T+1)*ν
  signal : 4*M.lower*M.p*((T+1)*ν) ≤ ∫ x, lowerSignal x ∂law
  error_mean : (M.upper*M.p/M.error+1)*(∫ x, error x ∂law) ≤ 2*M.lower*M.p*((T+1)*ν)
  iid_upper : ∀ x, M.iid (W x) ≤ M.upper*M.p*v x + error x
  pattern_upper : ∀ x s, M.pattern s (W x) ≤ M.upper*M.expected s*v x + error x
  order_upper : ∀ x j s, M.violation j s (W x) ≤ error x

axiom select {b : ℕ} (M : Tests b) (T ν : ℝ) (hT : 0 ≤ T) (hν : 0 < ν)
    {Ω : Type} [MeasurableSpace Ω] (D : Exterior M T ν Ω) :
    ∃ x, M.accepts (D.v x) (D.W x)


end
end Lax641446.ExteriorSelection
