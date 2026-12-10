import Lax641446.PrimaryScoreCoordinates

/-!
---
title: Norms of the primary amplitude responses
type: lemma
---
Fix all presentations and all frozen amplitudes. The remaining
single-amplitude increments are orthogonal. Their conditional energy is
at most a quarter for a Boolean lookup and their mean total energy is
at most its variance. Projecting each increment onto the exterior and
its own complete slot gives the captured increment.
-/

namespace Lax641446.ScoreAmplitudeBounds
open MeasureTheory Lax641446.ScoreFreezing Lax641446.ScoreMarginals Lax641446.ScoreCapture
open Lax641446.EntropyRounding Lax641446.PrimaryScoreCoordinates Lax641446.PrimaryScoreLaw
open Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.FiniteWeights Lax641446.ScoreNoiseSpectrum
noncomputable section
variable {M : ℕ} {h : Fin M → ℕ}

def background (F : Finset (Slot h)) : Finset (Coord h) :=
  presentations h ∪ (Finset.univ.filter (fun c => c.1 ∈ F))

variable {X : Coord h → Type} [∀ c, MeasurableSpace (X c)] (μ : (c : Coord h) → Measure (X c))

def basic (F : Finset (Slot h)) (i : Slot h) (f : ((c : Coord h) → X c) → ℝ) (x : (c : Coord h) → X c) :=
  reveal μ (insert (i,true) (background F)) f x - reveal μ (background F) f x

def localEnergy (F : Finset (Slot h)) (f : ((c : Coord h) → X c) → ℝ) (x : (c : Coord h) → X c) :=
  ∑ i : Slot h, reveal μ (background F) (fun y => (basic μ F i f y)^2) x

axiom tower [∀ i, IsProbabilityMeasure (μ i)] (F : Finset (Slot h)) (i : Slot h) (f : ((c : Coord h) → X c) → ℝ)
    (mf : Measurable f) (C : ℝ) (cap : ∀ x, |f x| ≤ C) (x : (c : Coord h) → X c) :
    reveal μ (both F i) (basic μ F i f) x = reveal μ (both F i) f x - reveal μ (present F i) f x

axiom conditional [∀ i, IsProbabilityMeasure (μ i)] (F : Finset (Slot h)) (H : ((c : Coord h) → X c) → Bool)
    (mH : Measurable H) (x : (c : Coord h) → X c) :
    localEnergy μ F (fun y => indicator (H y)) x ≤ 1/4

axiom average [∀ i, IsProbabilityMeasure (μ i)] (H : ((c : Coord h) → X c) → Bool) (mH : Measurable H) :
    let f := fun y => indicator (H y)
    let m := ∫ x, f x ∂Measure.pi μ
    mean (freezeLaw h) (fun u => ∫ x, localEnergy μ (frozen u) f x ∂Measure.pi μ) ≤ m*(1-m)

/-- Bessel's inequality for the change in all active amplitude responses after smoothing. -/
axiom perturbation [∀ i, IsProbabilityMeasure (μ i)] (F S : Finset (Slot h)) (f g : ((c : Coord h) → X c) → ℝ)
    (mf : Measurable f) (mg : Measurable g) (C D : ℝ) (hf : ∀ x, |f x|≤C) (hg : ∀ x, |g x|≤D) :
    (∑ i ∈ S, ∫ x, (basic μ F i f x - basic μ F i g x)^2 ∂Measure.pi μ) ≤ ∫ x, (f x-g x)^2 ∂Measure.pi μ

/-- On a replaced slot the smoothed value ignores the old primary amplitude. -/
def Ignores (i : Slot h) (f : ((c : Coord h) → X c) → ℝ) :=
  ∀ x y, (∀ c, c≠(i,true) → x c=y c) → f x=f y

axiom shared_projection [∀ i, IsProbabilityMeasure (μ i)] (F : Finset (Slot h)) (i : Slot h)
    (shared replaced : ((c : Coord h) → X c) → ℝ) (ms : Measurable shared) (mr : Measurable replaced)
    (C D : ℝ) (hs : ∀ x, |shared x|≤C) (hr : ∀ x, |replaced x|≤D) (ignores : Ignores i replaced) (α : ℝ) :
    basic μ F i (fun x => (1-α)*shared x+α*replaced x) = fun x => (1-α)*basic μ F i shared x

axiom amplitude {b : ℕ} (P : Law (Predicate b)) (ss : List ℝ) (e : Slot h ≃ Fin ss.length)
    (H : Score b → Bool) (mH : Measurable H) (k : ℕ) (room : ∀ j, 2*k ≤ h j)
    (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (large : 1 ≤ k*ρ) :
    let m := ∫ Y, indicator (H Y) ∂demand P ss
    let ν := m*(1-m)
    let f := fun v => indicator (H (score ss e v))
    let μ := entry (h := h) P
    noise μ (slotNumber h) ρ h0 h1 f ≤ ν/16 →
      (mean (freezeLaw h) (fun u => ∫ x, localEnergy μ (frozen u) f x ∂Measure.pi μ) ≤ ν) ∧
      (∀ F x, localEnergy μ F f x ≤ 1/4) ∧
      (1/4:ℝ)^(k+2)*ν ≤ mean (freezeLaw h) (fun u => ∑ i : Slot h,
        ∫ x, (reveal μ (both (frozen u) i) (basic μ (frozen u) i f) x)^2 ∂Measure.pi μ)

end
end Lax641446.ScoreAmplitudeBounds
