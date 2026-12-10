import Lax641446.ScoreFreezing
import Lax641446.ScoreNoiseSpectrum

/-!
---
title: Amplitude energy captured by the frozen exterior
type: lemma
---
Separate the presentation and amplitude coordinates of each slot. For a
fixed freeze set compare the two conditional means obtained by revealing
a distinguished slot with and without its amplitude. The sum of their
squared differences captures a fixed fraction of the low-degree energy
involving an amplitude.
-/

namespace Lax641446.ScoreCapture
open MeasureTheory Lax641446.ScoreFreezing Lax641446.ScoreMarginals Lax641446.ScoreNoiseSpectrum
open Lax641446.EntropyRounding
open scoped Classical
noncomputable section

variable {M : ℕ}
abbrev Slot (h : Fin M → ℕ) := (j : Fin M) × Fin (2*h j)
abbrev Coord (h : Fin M → ℕ) := Slot h × Bool
variable {h : Fin M → ℕ}

def frozen (u : (j : Fin M) → Half (h j)) : Finset (Slot h) :=
  Finset.univ.filter (fun i => i.2 ∈ (u i.1).val)

def present (F : Finset (Slot h)) (i : Slot h) : Finset (Coord h) :=
  insert (i,false) (Finset.univ.filter (fun c => c.1 ∈ F))

def both (F : Finset (Slot h)) (i : Slot h) := insert (i,true) (present F i)

def hit (F : Finset (Slot h)) (i : Slot h) (s : Finset (Coord h)) : Prop :=
  s ⊆ both F i ∧ ¬ s ⊆ present F i

def active (k : ℕ) (s : Finset (Coord h)) : Prop :=
  (∃ i, (i,true) ∈ s) ∧ (s.image Prod.fst).card ≤ k

def presentations (h : Fin M → ℕ) : Finset (Coord h) := Finset.univ.filter (fun c => c.2 = false)

def slotNumber (h : Fin M → ℕ) (c : Coord h) := Fintype.equivFin (Slot h) c.1

variable {X : Coord h → Type} [∀ i, MeasurableSpace (X i)] (μ : (i : Coord h) → Measure (X i))

def captured (f : ((i : Coord h) → X i) → ℝ) : ℝ :=
  mean (freezeLaw h) (fun u => ∑ i : Slot h, ∫ x,
    (reveal μ (both (frozen u) i) f x - reveal μ (present (frozen u) i) f x)^2 ∂Measure.pi μ)

axiom projection [∀ i, IsProbabilityMeasure (μ i)] (f : ((i : Coord h) → X i) → ℝ)
    (mf : Measurable f) (C : ℝ) (cap : ∀ x, |f x| ≤ C) :
    captured μ f = ∑ s, (mean (freezeLaw h) (fun u => ∑ i : Slot h,
      if hit (frozen u) i s then 1 else 0))*mass μ f s

axiom signal [∀ i, IsProbabilityMeasure (μ i)] (k : ℕ) (room : ∀ j, 2*k ≤ h j)
    (f : ((i : Coord h) → X i) → ℝ) (mf : Measurable f) (C : ℝ) (cap : ∀ x, |f x| ≤ C) :
    (1/4:ℝ)^k*(∑ s : Finset (Coord h) with active k s, mass μ f s) ≤ captured μ f

axiom from_noise [∀ i, IsProbabilityMeasure (μ i)] (k : ℕ) (room : ∀ j, 2*k ≤ h j)
    (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (large : 1 ≤ k*ρ)
    (f : ((i : Coord h) → X i) → ℝ) (mf : Measurable f) (C : ℝ) (cap : ∀ x, |f x| ≤ C)
    (ν : ℝ) (positive : 0 ≤ ν)
    (erasure : ν/2 ≤ (∫ x, (f x)^2 ∂Measure.pi μ)-(∫ x, (reveal μ (presentations h) f x)^2 ∂Measure.pi μ))
    (resampling : noise μ (slotNumber h) ρ h0 h1 f ≤ ν/16) :
    (1/4:ℝ)^(k+2)*ν ≤ captured μ f

end
end Lax641446.ScoreCapture
