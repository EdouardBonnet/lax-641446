import Lax641446.ScoreAmplitudeBounds

/-!
---
title: Keeping full primary presentations in the experiment
type: lemma
---
Different discrete query presentations may encode the same predicate.
Keeping these labels throughout the independent product has no effect
on the conditional projections of a lookup of the primary score. The
amplitude bounds therefore hold when the frozen exterior reveals the
original presentations and their question lists.
-/

namespace Lax641446.PrimaryPresentations
open MeasureTheory Lax641446.ScoreMarginals Lax641446.ScoreNoiseSpectrum Lax641446.ScoreCapture
open Lax641446.ScoreAmplitudeBounds Lax641446.PrimaryScoreCoordinates Lax641446.PrimaryScoreLaw
open Lax641446.EntropyRounding Lax641446.ExteriorSelection Lax641446.PrefixLaws Lax641446.ScoreFreezing
open Lax641446.RoundedScores Lax641446.FiniteWeights
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → Type} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]

def applyEach (q : (i : ι) → X i → Y i) (x : (i : ι) → X i) (i : ι) := q i (x i)

axiom reveal_map (μ : (i : ι) → Measure (X i)) (η : (i : ι) → Measure (Y i))
    [∀ i, IsProbabilityMeasure (η i)] (q : (i : ι) → X i → Y i) (hq : ∀ i, MeasurePreserving (q i) (μ i) (η i))
    (S : Finset ι) (f : ((i : ι) → Y i) → ℝ) (mf : Measurable f) (x : (i : ι) → X i) :
    reveal μ S (fun y => f (applyEach q y)) x = reveal η S f (applyEach q x)

abbrev Input (A : Type) : Bool → Type
  | false => A
  | true => ℝ

@[reducible] instance inputSpace (A : Type) [MeasurableSpace A] : (d : Bool) → MeasurableSpace (Input A d)
  | false => inferInstanceAs (MeasurableSpace A)
  | true => inferInstanceAs (MeasurableSpace ℝ)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {b M : ℕ} {h : Fin M → ℕ}

def field (P : Law A) : (d : Bool) → Measure (Input A d)
  | false => (pmf P).toMeasure
  | true => amplitude

abbrev raw (P : Law A) (c : Coord h) := field P c.2

def read (r : A → Predicate b) (c : Coord h) : Input A c.2 → Value b c.2 :=
  match c with
  | (_, false) => r
  | (_, true) => id

axiom labelled {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {b M : ℕ}
    {h : Fin M → ℕ} (P : Law A) (r : A → Predicate b) (ss : List ℝ) (e : Slot h ≃ Fin ss.length)
    (H : Score b → Bool) (mH : Measurable H) (k : ℕ) (room : ∀ j, 2*k ≤ h j)
    (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (large : 1 ≤ k*ρ) :
    let μ := raw (h := h) P
    let f := fun x => indicator (H (score ss e (applyEach (read r) x)))
    let m := ∫ Y, indicator (H Y) ∂demand (mapLaw P r) ss
    let ν := m*(1-m)
    noise μ (slotNumber h) ρ h0 h1 f ≤ ν/16 →
      (mean (freezeLaw h) (fun u => ∫ x, localEnergy μ (frozen u) f x ∂Measure.pi μ) ≤ ν) ∧
      (∀ F x, localEnergy μ F f x ≤ 1/4) ∧
      (1/4:ℝ)^(k+2)*ν ≤ mean (freezeLaw h) (fun u => ∑ i : Slot h,
        ∫ x, (reveal μ (both (frozen u) i) (basic μ (frozen u) i f) x)^2 ∂Measure.pi μ)

end
end Lax641446.PrimaryPresentations
