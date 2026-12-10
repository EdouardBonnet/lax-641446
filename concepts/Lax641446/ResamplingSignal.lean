import Lax641446.ResamplingLaw

/-!
---
title: The amplitude signal supplied by the actual resampling comparison
type: lemma
---
The product refresh measure can also be sampled by keeping or replacing
whole slots under a single independent mask. This couples exactly the
presentation and amplitude coordinates used in the capture argument.
-/
namespace Lax641446.ResamplingSignal
open MeasureTheory Lax641446.ExteriorSelection Lax641446.ScoreNoiseSpectrum Lax641446.ScoreMarginals
open Lax641446.ScoreResampling Lax641446.EntropyRounding Lax641446.FiniteWeights
open Lax641446.ScoreCapture Lax641446.PrimaryScoreCoordinates Lax641446.PrimaryScoreLaw Lax641446.RoundedScores
open Lax641446.ScoreCells Lax641446.DemandTemplate Lax641446.ResamplingTemplate
noncomputable section

def spliceSlots {n N : ℕ} {Y : Type} (a : Fin n ≃ Fin N) (m : Fin N → Bool) (x y : Fin n → Y) : Fin n → Y :=
  fun i => if m (a i) then x i else y i

axiom mask_distance {n N : ℕ} {Y : Type} [MeasurableSpace Y] (a : Fin n ≃ Fin N) (μ : Measure Y) [IsProbabilityMeasure μ]
    (ρ : ℝ) (h0 : 0≤ρ) (h1 : ρ≤1) (H : (Fin n → Y) → Bool) (mH : Measurable H) :
    (∫ z, disagree (H (fun i => (z i).1)) (H (fun i => (z i).2)) ∂Measure.pi (fun _ : Fin n => refresh μ ρ)) =
      mean (maskLaw N ρ h0 h1) (fun m => ∫ x, ∫ y, disagree (H x) (H (spliceSlots a m x y))
        ∂Measure.pi (fun _ : Fin n => μ) ∂Measure.pi (fun _ : Fin n => μ))

def ungroup {b n m : ℕ} {h : Fin m → ℕ} (e : Slot h ≃ Fin n) (z : Fin n → Predicate b × ℝ) : Sample b h
  | (i,false) => (z (e i)).1
  | (i,true) => (z (e i)).2

axiom lookup {b k d q r m : ℕ} {h : Fin m → ℕ} (C : Lax641446.ScoreKeys.Coding b q) (ss : List ℝ)
    (hr : 0<r) (hd : 0<d) (draw : Fin d → Program b k) (fit : ss.length*k≤C.arity) (W : ℕ)
    (e : Slot h ≃ Fin ss.length) (H : Score b → Bool) (mH : Measurable H) :
    let P := predicateLaw hd draw
    let ρ := 1/(r:ℝ)
    let f := fun x => indicator (H (Lax641446.PrimaryScoreCoordinates.score ss e x))
    (scheme C ss hr hd draw fit W).raw (fun X Y => disagree (H X) (H Y)) =
      W*noise (entry P) (slotNumber h) ρ (by dsimp [ρ]; positivity)
        (by exact (div_le_one (by positivity)).mpr (by exact_mod_cast hr)) f

end
end Lax641446.ResamplingSignal
