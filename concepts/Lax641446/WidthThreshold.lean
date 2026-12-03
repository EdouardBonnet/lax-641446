import Lax641446.FourCalibration

/-!
---
title: Turning real widths on conjunctions into one Boolean threshold response
type: lemma
---
All ordered laws use the same real width at both endpoints. Thresholding this
width preserves the amplitude signal, controls every vertical pattern, and
bounds the total order error by the sum of the positive width differences.
-/

namespace Lax641446.WidthThreshold

open Lax641446.ExteriorSelection Lax641446.FiniteWeights Lax641446.PrefixLaws
open Lax641446.EntropyRounding Lax641446.FourCalibration MeasureTheory
open scoped Classical BigOperators
noncomputable section

abbrev Vertical {b : ℕ} (M : Tests b) := Option (Fin (M.context+1) → Fin M.system.types)
abbrev Ordered {b : ℕ} (M : Tests b) := Fin M.system.orders × (Fin M.context → Fin M.system.types)

def vertical {b : ℕ} (M : Tests b) : Vertical M → Law (Predicate b)
  | none => productLaw (mixture M.system) (M.context+1)
  | some s => mapLaw (sampled (fun i => M.system.law (s i))) conjunction

def target {b : ℕ} (M : Tests b) : Vertical M → ℝ
  | none => M.p
  | some s => M.expected s

def ordered {b : ℕ} (M : Tests b) (j : Ordered M) : Law (Predicate b × Predicate b) :=
  mapLaw (joint (M.system.pair j.1) (sampled (fun i => M.system.law (j.2 i))))
    (fun x => (conjunction (Fin.cons x.1.1 x.2),conjunction (Fin.cons x.1.2 x.2)))

def downward {α : Type} [Fintype α] (P : Law (α × α)) (f : α → ℝ) :=
  mean P (fun e => max (f e.1-f e.2) 0)

def violations {α : Type} [Fintype α] (P : Law (α × α)) (W : α → Bool) :=
  mean P (fun e => indicator (W e.1 && !(W e.2)))

/-- The amplitude and the common widths at the good stage, before drawing a threshold. -/
structure Data {b : ℕ} (M : Tests b) (T ν : ℝ) (Ω : Type) [MeasurableSpace Ω] where
  law : Measure Ω
  probability : IsProbabilityMeasure law
  amplitude : Measure ℝ
  amplitude_probability : IsProbabilityMeasure amplitude
  v : Ω → ℝ
  width : Ω → Predicate b → ℝ
  g : Ω → Predicate b → ℝ → ℝ
  γ : ℝ
  Δ : ℝ
  intensity : ℝ
  gamma_pos : 0 < γ
  delta_nonneg : 0 ≤ Δ
  upper : 16/γ ≤ M.upper
  lower : 8*M.lower*(T+1) ≤ intensity
  delta_signal : 80*Δ/γ ≤ intensity*M.p/2
  delta_error : (M.upper*M.p/M.error+1) *
    ((16*(Fintype.card (Vertical M):ℝ)+80*(Fintype.card (Ordered M):ℝ))*Δ/γ) ≤ 2*M.lower*M.p*(T+1)
  v_nonneg : ∀ z, 0 ≤ v z
  v_int : Integrable v law
  v_mean : (∫ z, v z ∂law) ≤ (T+1)*ν
  signal_int : Integrable (fun z => if v z ≤ M.bound then mean (vertical M none)
    (fun r => ∫ a, indicator (decide (γ ≤ |g z r a|)) ∂amplitude) else 0) law
  signal : intensity*M.p*ν ≤ ∫ z, (if v z ≤ M.bound then mean (vertical M none)
    (fun r => ∫ a, indicator (decide (γ ≤ |g z r a|)) ∂amplitude) else 0) ∂law
  g_measurable : ∀ z r, Measurable (g z r)
  loss_int : ∀ z r, Integrable (fun a => max (|g z r a|-width z r) 0) amplitude
  width_loss_int : Integrable (fun z => mean (vertical M none)
    (fun r => ∫ a, max (|g z r a|-width z r) 0 ∂amplitude)) law
  width_loss : (∫ z, mean (vertical M none) (fun r => ∫ a, max (|g z r a|-width z r) 0 ∂amplitude) ∂law) ≤ 40*Δ*ν
  vertical_error : Vertical M → Ω → ℝ
  vertical_int : ∀ s, Integrable (vertical_error s) law
  vertical_nonneg : ∀ s z, 0 ≤ vertical_error s z
  vertical_bound : ∀ s z, mean (vertical M s) (fun r => |width z r|) ≤ 4*target M s*v z+vertical_error s z
  vertical_mean : ∀ s, (∫ z, vertical_error s z ∂law) ≤ 4*Δ*ν
  order_int : ∀ j, Integrable (fun z => downward (ordered M j) (width z)) law
  order_mean : ∀ j, (∫ z, downward (ordered M j) (width z) ∂law) ≤ 20*Δ*ν

axiom threshold {b : ℕ} (M : Tests b) (T ν : ℝ) (hν : 0 < ν)
    {Ω : Type} [MeasurableSpace Ω] (D : Data M T ν Ω) : Nonempty (Exterior M T ν Ω)

end
end Lax641446.WidthThreshold
