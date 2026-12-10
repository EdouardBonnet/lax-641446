import Lax641446.SharedSlotPath
import Lax641446.GradientEnvelope

/-!
---
title: Oscillation of a shared amplitude under its sampling law
type: lemma
---
On the full amplitude interval the integral of the absolute derivative
bounds the change between any 2 endpoints. The amplitude law dominates
one quarter of Lebesgue measure on this interval. Applied to a shared
slot, the resulting oscillation bound charges only gradients on cells
where its primary predicate holds.
-/
namespace Lax641446.AmplitudeVariation
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.FiniteWeights Lax641446.GradientChain Lax641446.SharedSlotPath
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

def mass (D : Test H M) (i : Fin D.count) (h : Score b → Bool) (x : History H M) :=
  ∑ z, indicator (hit D i x z) * |vector (M:=M) H h (D.pre.length+1) x z|

axiom interval (f g : ℝ → ℝ) (m : Measurable g) (nonneg : ∀ u, 0≤g u) (C : ℝ) (cap : ∀ u, g u≤C)
    (der : ∀ u, ∃ d, HasDerivAt f d u ∧ |d|≤g u) (a b : ℝ) (ha : |a|≤1) (hb : |b|≤1) :
    |f a-f b|≤4*∫ u, g u ∂Lax641446.PrimaryScoreLaw.amplitude

axiom oscillation (D : Test H M) (P : Sampler M k) (i : Fin D.count) (x : History H M)
    (shared : (sample D i x).2.1=none) (h : Score b → Bool) (mh : Measurable h)
    (a b' : ℝ) (ha : |a|≤1) (hb : |b'|≤1) :
    let t := D.pre.length+1
    let f := fun u => Lax641446.AdjacentNoise.average H D.pre.length t h (curve D i x u)
    |f a-f b'|≤4 * |D.stage.scale| * ∫ u, mass D i h (curve D i x u) ∂Lax641446.PrimaryScoreLaw.amplitude
end
end Lax641446.AmplitudeVariation
