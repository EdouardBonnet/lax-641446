import Lax641446.FrozenScoreExperiment

/-!
---
title: Coupled smoothing noises along the actual partitions
type: construction
---
Independently sample a vector of quartic noises for the formal cells
at each level. The history determines which entry an assignment reads,
and both sides of a comparison share the preceding vectors. Adding one
more noise costs at most its radius at every witness.
-/
namespace Lax641446.HistoryNoise
open MeasureTheory Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.ScoreHistory
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.PresentedTrials Lax641446.CellSmoothing
noncomputable section
variable {b k : ℕ}

def Noise (k : ℕ) : ℕ → List Stage → Type
  | l, [] => Vec (2^l)
  | l, j::js => Vec (2^l) × Noise k (nextSize k l j) js
@[reducible] instance noiseSpace (k : ℕ) : (l : ℕ) → (js : List Stage) → MeasurableSpace (Noise k l js)
  | l, [] => inferInstanceAs (MeasurableSpace (Vec (2^l)))
  | l, j::js => @Prod.instMeasurableSpace (Vec (2^l)) (Noise k (nextSize k l j) js) inferInstance (noiseSpace k _ js)
def noiseLaw (k : ℕ) : (l : ℕ) → (js : List Stage) → (ℕ → ℝ) → Measure (Noise k l js)
  | l, [], ξ => law (2^l) (ξ 0)
  | l, j::js, ξ => (law (2^l) (ξ 0)).prod (noiseLaw k (nextSize k l j) js (fun i => ξ (i+1)))

def shift {M : Tests b} : {l : ℕ} → (old : Names b l) → (js : List Stage) → ℕ → World M k l js → Noise k l js → Score b
  | _, old, [], _, _, r, w => r (cell old w)
  | _, old, _::_, 0, _, r, w => r.1 (cell old w)
  | _, old, _::js, t+1, x, r, w => r.1 (cell old w) + shift (nextNames old x.1) js t x.2 r.2 w

def table (k : ℕ) : (l : ℕ) → (js : List Stage) → ℕ → Noise k l js → Fin (2^(endSize k l js)) → ℝ
  | _, [], _, r, z => r z
  | l, j::js, 0, r, z => r.1 (prefixCell k l (j::js) z)
  | l, j::js, t+1, r, z => r.1 (prefixCell k l (j::js) z)+table k (nextSize k l j) js t r.2 z

axiom localization {M : Tests b} {l : ℕ} (old : Names b l) (js : List Stage) (t : ℕ)
    (x : World M k l js) (r : Noise k l js) (w : Assignment b) :
    shift old js t x r w = table k l js t r (cell (ending old js x) w)

def budget : List Stage → (ℕ → ℝ) → ℕ → ℝ
  | [], ξ, _ => ξ 0
  | _::_, ξ, 0 => ξ 0
  | _::js, ξ, t+1 => ξ 0+budget js (fun i => ξ (i+1)) t

axiom measurable {M : Tests b} {l : ℕ} (old : Names b l) (js : List Stage) (t : ℕ) (w : Assignment b) :
    Measurable (fun z : World M k l js × Noise k l js => shift old js t z.1 z.2 w)

axiom support {M : Tests b} (k l : ℕ) (js : List Stage) (ξ : ℕ → ℝ) (pos : ∀ i, 0 < ξ i) :
    IsProbabilityMeasure (noiseLaw k l js ξ) ∧ ∀ᵐ r ∂noiseLaw k l js ξ,
      ∀ (old : Names b l) (x : World M k l js) (w : Assignment b) (t : ℕ),
      |shift old js t x r w| ≤ budget js ξ t ∧
      (t < js.length → |shift old js (t+1) x r w-shift old js t x r w| ≤ ξ (t+1))

axiom key_local {M : Tests b} (P : Sampler M k) {q l : ℕ} (C : Coding b q) (old : Names b l) (js : List Stage)
    (ξ : ℕ → ℝ) (pos : ∀ i, 0 < ξ i) (t u : ℕ) (arity : C.arity=endSize k 0 js+endSize k l js)
    (radius : 2*(js.map (fun j => (j.count:ℝ)*|j.scale|)).sum + budget js ξ u ≤ C.radius) :
    ∀ᵐ z ∂(Lax641446.FrozenScoreExperiment.law P l js).prod (noiseLaw k l js ξ),
      C.Local (Lax641446.FrozenScoreExperiment.score old js t z.1 + shift old js u z.1.2 z.2)

axiom added {M : Tests b} {l : ℕ} (old : Names b l) (js : List Stage) (ξ : ℕ → ℝ) (pos : ∀ i, 0 < ξ i)
    (μ : Measure (World M k l js)) [IsProbabilityMeasure μ] (t : ℕ) (valid : t < js.length) (w : Assignment b) :
    let diff := fun z : World M k l js × Noise k l js => shift old js (t+1) z.1 z.2 w-shift old js t z.1 z.2 w
    Integrable diff (μ.prod (noiseLaw k l js ξ)) ∧ (∫ z, |diff z| ∂μ.prod (noiseLaw k l js ξ)) ≤ ξ (t+1)

axiom cumulative {M : Tests b} (P : Sampler M k) (p : ℝ) (m : ℕ) (hp : 0 < p) (hm : 0 < m)
    {l : ℕ} (old : Names b l) (js : List Stage) (fits : ∀ j ∈ js, j.count*j.scale^2*p*m ≤ 4)
    (ξ : ℕ → ℝ) (pos : ∀ i, 0 < ξ i) (t u : ℕ) (w : Assignment b) :
    let μ := (Lax641446.FrozenScoreExperiment.law P l js).prod (noiseLaw k l js ξ)
    let diff := fun z : Lax641446.FrozenScoreExperiment.Sample M k l js × Noise k l js =>
      Lax641446.FrozenScoreExperiment.score old js t z.1 w + shift old js u z.1.2 z.2 w - Lax641446.FrozenScoreExperiment.score old js 0 z.1 w
    Integrable diff μ ∧ (∫ z, |diff z| ∂μ) ≤ ((js.take t).map (allocation p m)).sum + budget js ξ u

end
end Lax641446.HistoryNoise
