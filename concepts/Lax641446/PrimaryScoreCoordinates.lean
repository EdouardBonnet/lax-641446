import Lax641446.ScoreCapture
import Lax641446.ScoreErasureProduct

/-!
---
title: Independent coordinates of the primary score experiment
type: construction
---
A separate coordinate holds each sampled predicate and each half-erased
amplitude. Adding the resulting slot contributions gives the demand score.
Projection onto all presentations is exactly integration against the
independent amplitudes for that presentation tuple.
-/

namespace Lax641446.PrimaryScoreCoordinates
open MeasureTheory Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.FiniteWeights
open Lax641446.PrimaryScoreLaw Lax641446.ScoreCapture Lax641446.ScoreMarginals Lax641446.ScoreNoiseSpectrum
noncomputable section

abbrev Value (b : ℕ) : Bool → Type
  | false => Predicate b
  | true => ℝ

@[reducible] instance space (b : ℕ) : (d : Bool) → MeasurableSpace (Value b d)
  | false => inferInstanceAs (MeasurableSpace (Predicate b))
  | true => inferInstanceAs (MeasurableSpace ℝ)

def atom {b : ℕ} (P : Law (Predicate b)) : (d : Bool) → Measure (Value b d)
  | false => (pmf P).toMeasure
  | true => amplitude

variable {b M : ℕ} {h : Fin M → ℕ}
abbrev entry (P : Law (Predicate b)) (c : Coord h) := atom P c.2
abbrev Sample (b : ℕ) (h : Fin M → ℕ) := (c : Coord h) → Value b c.2

def addSlots (ss : List ℝ) (r : Fin ss.length → Predicate b) (a : Fin ss.length → ℝ) (B : Score b) : Score b :=
  fun w => B w + ∑ j, ss.get j*a j*indicator (r j w)

def score (ss : List ℝ) (e : Slot h ≃ Fin ss.length) (v : Sample b h) :=
  addSlots ss (fun j => v (e.symm j,false)) (fun j => v (e.symm j,true)) 0

axiom demand_law (P : Law (Predicate b)) (ss : List ℝ) (e : Slot h ≃ Fin ss.length)
    (F : Score b → ℝ) (mf : Measurable F) (C : ℝ) (cap : ∀ x, |F x| ≤ C) :
    (∫ v, F (score ss e v) ∂Measure.pi (entry (h := h) P)) = ∫ Y, F Y ∂demand P ss

axiom conditional (P : Law (Predicate b)) (ss : List ℝ) (e : Slot h ≃ Fin ss.length)
    (F : Score b → ℝ) (mf : Measurable F) (C : ℝ) (cap : ∀ x, |F x| ≤ C) (v : Sample b h) :
    reveal (entry P) (presentations h) (fun x => F (score ss e x)) v =
      ScoreErasureProduct.conditioned ss (fun j => v (e.symm j,false)) F 0

axiom amplitude_signal (P : Law (Predicate b)) (ss : List ℝ) (e : Slot h ≃ Fin ss.length)
    (H : Score b → Bool) (mH : Measurable H) (k : ℕ) (room : ∀ j, 2*k ≤ h j)
    (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (large : 1 ≤ k*ρ) :
    let m := ∫ Y, indicator (H Y) ∂demand P ss
    let ν := m*(1-m)
    let f := fun v => indicator (H (score ss e v))
    noise (entry P) (slotNumber h) ρ h0 h1 f ≤ ν/16 →
      (1/4:ℝ)^(k+2)*ν ≤ captured (entry P) f

end
end Lax641446.PrimaryScoreCoordinates
