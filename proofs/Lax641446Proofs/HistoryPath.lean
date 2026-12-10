import Lax641446.HistoryPath
import Lax641446Proofs.GradientChain

namespace Lax641446Proofs.HistoryPath
open MeasureTheory Lax641446.ScoreHistory Lax641446.HistoryNoise Lax641446.ScoreKeys Lax641446.ScoreCells
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.CellSmoothing Lax641446.GradientChain
open Lax641446.CumulativeComparison Lax641446.FiniteWeights Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.HistoryPath Lax641446.HistoryProjection
open scoped Classical
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters}

private theorem endpoint {l : ℕ} (o : Names b l) (pre post : List Stage) (x : World M k l (pre++post)) (w : Assignment b) :
    Lax641446.HistoryVariation.sizeAt k l (pre++post) pre.length=endSize k l pre ∧
    (cell (Lax641446.HistoryVariation.levelNames o (pre++post) pre.length x) w).val=
      (cell (ending o pre (Lax641446.HistorySplit.split l pre post x).1) w).val := by
  induction pre generalizing l with
  | nil => cases post <;> exact ⟨rfl,rfl⟩
  | cons a pre ih => exact ih (nextNames o x.1) x.2

private theorem relabel {m n : ℕ} (e : m=n) (ξ : ℝ) (g : Vec m → ℝ) :
    (∫ r, g r ∂Lax641446.CellSmoothing.law m ξ) = ∫ r, g (fun i => r (i.cast e)) ∂Lax641446.CellSmoothing.law n ξ := by subst n; rfl

private def row (js : List Stage) (t : ℕ) (x : Lax641446.FrozenScoreExperiment.Sample M k 0 js)
    (B : Score b) (h : Score b → Bool) (z : Noise k 0 js × Vec (count k js t)) :=
  indicator (h (fun w => B w+prefixShift js t (x,z.1) w+z.2 (Lax641446.HistoryPath.address js t x w)))

private theorem row_reg (js : List Stage) (t : ℕ) (x : Lax641446.FrozenScoreExperiment.Sample M k 0 js)
    (B : Score b) (h : Score b → Bool) (mh : Measurable h) :
    Measurable (row js t x B h) ∧ ∀ z, |row js t x B h z|≤1 := by
  have meas (w : Assignment b) : Measurable (fun r : Noise k 0 js => prefixShift js t (x,r) w) := by
    cases t with
    | zero => exact measurable_const
    | succ t =>
      change Measurable (fun r : Noise k 0 js => shift Fin.elim0 js t x.2 r w)
      exact (Lax641446Proofs.HistoryNoise.measurable Fin.elim0 js t w).comp ((measurable_const (a:=x.2)).prodMk measurable_id)
  refine ⟨(measurable_of_finite indicator).comp (mh.comp (measurable_pi_lambda _ (fun w => (measurable_const.add ((meas w).comp measurable_fst)).add ((measurable_pi_apply _).comp measurable_snd)))),?_⟩
  intro z
  unfold row
  cases h _ <;> norm_num [indicator]

private theorem represented (js pre post : List Stage) (eq : js=pre++post) (t : ℕ) (time : pre.length=t)
    (ξ : ℕ → ℝ) (pos : ∀ j, 0<ξ j) (x : Lax641446.FrozenScoreExperiment.Sample M k 0 js) (B : Score b)
    (h : Score b → Bool) (mh : Measurable h) (v : Vec (count k js t)) :
    Lax641446.HistoryPath.value js ξ t x B h v=Lax641446.CellSmoothing.smoothed (ξ t) (preceding js ξ t x B h) v := by
  subst js t
  let js := pre++post
  let t := pre.length
  let η := noiseLaw k 0 js ξ
  let ρ := Lax641446.CellSmoothing.law (count k js t) (ξ t)
  have pη : IsProbabilityMeasure η := (Lax641446Proofs.HistoryNoise.support (M:=M) k 0 js ξ pos).1
  have pρ : IsProbabilityMeasure ρ := (Lax641446Proofs.CellSmoothing.product _ _ (pos t)).1
  let c := Lax641446.HistoryPath.address js t x
  let obs (a : Score b) := indicator (h (fun w => B w+a w+v (c w)))
  have mo : Measurable obs := (measurable_of_finite indicator).comp (mh.comp (measurable_pi_lambda _ fun w => (measurable_const.add (measurable_pi_apply w)).add measurable_const))
  have bo (a) : |obs a|≤1 := by unfold obs; cases h _ <;> norm_num [indicator]
  have sep := Lax641446Proofs.LevelNoise.integrated Fin.elim0 pre post x.2 ξ pos obs mo 1 bo
  let old := ending Fin.elim0 pre (Lax641446.HistorySplit.split 0 pre post x.2).1
  have en := endpoint Fin.elim0 pre post x.2 (fun _ => false)
  have eqn : 2^(endSize k 0 pre)=count k js t := by
    unfold count
    rw [en.1]
    have : 0<2^(endSize k 0 pre) := Nat.pow_pos (by decide)
    omega
  let f (z : Noise k 0 js × Vec (count k js t)) := row js t x B h (z.1,v+z.2)
  obtain ⟨mF,bF⟩ := row_reg js t x B h mh
  have it : Integrable f (η.prod ρ) := .of_bound (mF.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ => bF _)
  change (∫ r, obs (shift Fin.elim0 js t x.2 r) ∂η)=∫ u, ∫ r, f (r,u) ∂η ∂ρ
  rw [←integral_integral_swap it]
  apply sep.trans
  apply integral_congr_ae
  filter_upwards with r
  rw [relabel eqn (ξ t) (fun u => obs (Lax641446.LevelNoise.prior Fin.elim0 js x.2 r t+fun w => u (cell old w)))]
  apply integral_congr_ae
  filter_upwards with u
  apply congrArg (fun a : Score b => indicator (h a))
  funext w
  have idx : (cell old w).cast eqn=c w := Fin.ext (endpoint Fin.elim0 pre post x.2 w).2.symm
  have prior : Lax641446.LevelNoise.prior Fin.elim0 js x.2 r t=prefixShift js t (x,r) := by
    generalize t=tt; cases tt <;> rfl
  change B w+(Lax641446.LevelNoise.prior Fin.elim0 js x.2 r t w+u ((cell old w).cast eqn))+v (c w)=
    B w+prefixShift js t (x,r) w+(v (c w)+u (c w))
  rw [idx,prior]
  ring

/--
---
conclusion: Lax641446.HistoryPath.smoothing
---
Split the history just before the requested noise vector. Its formal
coordinates are precisely those of the recorded partition at that
level. Redraw that vector, retaining all earlier shifts, and interchange
the two probability integrals. This gives the convolution at every
translation of the score.
-/
theorem smoothing (js : List Stage) (ξ : ℕ → ℝ) (pos : ∀ j, 0<ξ j) (t : ℕ) (valid : t≤js.length)
    (x : Lax641446.FrozenScoreExperiment.Sample M k 0 js) (B : Score b) (h : Score b → Bool) (mh : Measurable h) :
    Lax641446.HistoryPath.value js ξ t x B h=Lax641446.CellSmoothing.smoothed (ξ t) (preceding js ξ t x B h) :=
  funext fun v => represented js (js.take t) (js.drop t) (List.take_append_drop t js).symm t (by simp [List.length_take,Nat.min_eq_left valid]) ξ pos x B h mh v

/--
---
conclusion: Lax641446.HistoryPath.derivative
---
The fine convolution is continuously differentiable in the vector of
formal cell shifts. Differentiate along the prescribed velocity and
move each bounded coordinate derivative through the noise average.
The resulting coefficients are the gradient vector on this history.
-/
theorem derivative (H : Plan U k) (t : ℕ) (valid : t≤H.history.length) (h : Score b → Bool) (mh : Measurable h)
    (x : Lax641446.FrozenScoreExperiment.Sample M k 0 H.history) (d : Vec (count k H.history t)) :
    HasDerivAt (fun a : ℝ => Lax641446.HistoryPath.value H.history H.radius t x (Lax641446.FrozenScoreExperiment.score Fin.elim0 H.history t x) h (a • d))
      (∑ i, d i*vector (M:=M) H h t x i) 0 := by
  let js := H.history
  let B := Lax641446.FrozenScoreExperiment.score Fin.elim0 js t x
  let F := row js t x B h
  let η := noiseLaw k 0 js H.radius
  have pos (i) := ((Lax641446Proofs.FundedHistory.stages H).2.2.2 i).1
  have pη : IsProbabilityMeasure η := (Lax641446Proofs.HistoryNoise.support (M:=M) k 0 js H.radius pos).1
  have f := row_reg js t x B h mh
  let A := preceding js H.radius t x B h
  have ma : Measurable A := (f.1.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have bd (v) : |A v|≤1 := (norm_integral_le_of_norm_le_const (μ:=η) (f:=fun r => F (r,v)) (C:=1) (Filter.Eventually.of_forall fun _ => f.2 _)).trans (by simp)
  have ids (i) : gradient (H.radius t) A 0 i=vector (M:=M) H h t x i :=
    Lax641446Proofs.GradientAverages.exchange η _ (pos t) i F f.1 1 f.2
  rw [smoothing H.history H.radius pos t valid x _ h mh]
  simpa only [zero_add,zero_smul,ids] using Lax641446Proofs.CellSmoothing.path (H.radius t) (pos t) A ma 1 bd 0 d 0

end
end Lax641446Proofs.HistoryPath
