import Lax641446.HistoryGradients
import Lax641446Proofs.LevelNoise
import Lax641446Proofs.ScoreStageOrientation
import Lax641446Proofs.ScoreErasureProduct

namespace Lax641446Proofs.HistoryGradients
open MeasureTheory Lax641446.ScoreHistory Lax641446.HistoryNoise Lax641446.ScoreKeys Lax641446.ScoreCells
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.CellSmoothing
open Lax641446.HistoryProjection Lax641446.CumulativeComparison Lax641446.ProjectedGradients Lax641446.FiniteWeights
open Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.PresentedTrials Lax641446.HistoryGradients
open scoped Classical
noncomputable section
variable {b k n : ℕ} {M : Tests b} {U : Parameters}

private theorem indicator_bound (v : Bool) : |indicator v|≤1 := by cases v <;> norm_num [indicator]

theorem lookup_m {Ω : Type} [MeasurableSpace Ω] (B : Ω → Score b) (c : Ω → Assignment b → Fin n)
    (h : Score b → Bool) (mb : Measurable B) (mc : ∀ w, Measurable (fun z => c z w)) (mh : Measurable h) :
    Measurable (Lax641446.HistoryGradients.lookup B c h) := by
  apply (measurable_of_finite indicator).comp
  apply mh.comp
  apply measurable_pi_lambda
  intro w
  have ev : Measurable (fun z : Fin n × Vec n => z.2 z.1) := measurable_from_prod_countable_right measurable_pi_apply
  exact (((measurable_pi_apply w).comp mb).comp measurable_fst).add (ev.comp (((mc w).comp measurable_fst).prodMk measurable_snd))

private def withParent {Ω : Type} {m n : ℕ} (π : Fin m → Fin n) (η : ℝ) (F : Ω × Vec m → ℝ) (z : Ω × Vec m) :=
  earlier π η (fun v => F (z.1,v)) z.2

private theorem parent_regular {Ω : Type} [MeasurableSpace Ω] {m n : ℕ} (π : Fin m → Fin n) (η : ℝ)
    (pos : 0<η) (F : Ω × Vec m → ℝ) (mf : Measurable F) (bound : ∀ z, |F z|≤1) :
    Measurable (withParent π η F) ∧ ∀ z, |withParent π η F z|≤1 := by
  have p := (Lax641446Proofs.CellSmoothing.product n η pos).1
  have lift : Measurable (liftCells π) := measurable_pi_lambda _ fun j => measurable_pi_apply (π j)
  have a : Measurable (fun z : (Ω × Vec m) × Vec n => F (z.1.1,z.1.2+liftCells π z.2)) :=
    mf.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).add (lift.comp measurable_snd)))
  refine ⟨a.stronglyMeasurable.integral_prod_right'.measurable,fun z => ?_⟩
  exact (norm_integral_le_of_norm_le_const (μ:=Lax641446.CellSmoothing.law n η) (f:=fun r => F (z.1,z.2+liftCells π r)) (C:=1) (Filter.Eventually.of_forall fun _ => bound _)).trans (by simp)

private theorem relabel {m n : ℕ} (e : m=n) (ξ : ℝ) (g : Vec m → ℝ) :
    (∫ r, g r ∂Lax641446.CellSmoothing.law m ξ) = ∫ r, g (fun i => r (i.cast e)) ∂Lax641446.CellSmoothing.law n ξ := by
  subst n
  rfl

private theorem prefix_prior (js : List Stage) (j : ℕ) (z : WorldPair M k js) :
    prefixShift js j z=Lax641446.LevelNoise.prior Fin.elim0 js z.1.2 z.2 j := by cases j <;> rfl

/--
---
conclusion: Lax641446.HistoryGradients.parent_noise
---
Fix a history and average its fine lookup over all numerical noises.
Redraw the parent vector at its own radius. A refined cell reads the
fresh coordinate of its parent, so the resulting lookup averages the
parent shift before differentiating. The bounded signed derivative
commutes with both independent averages.
-/
theorem parent_noise (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    (ξ : ℕ → ℝ) (pos : ∀ i, 0<ξ i) (h : Score b → Bool) (mh : Measurable h)
    (x : Lax641446.FrozenScoreExperiment.Sample M k 0 js) (i : Fin (2^(nextSize k (endSize k 0 pre) s))) :
    let j := pre.length
    let c := refined js pre s post eq
    let B := base (M:=M) (k:=k) js j (j+1)
    average ξ (j+1) (base js (j+1) (j+1)) c h x i =
      ∫ r, gradient (ξ (j+1)) (earlier (parentIndex k pre s) (ξ j) (fun v => Lax641446.HistoryGradients.lookup B c h ((x,r),v))) 0 i ∂noiseLaw k 0 js ξ := by
  subst js
  let js := pre++s::post
  let j := pre.length
  let η := noiseLaw k 0 js ξ
  have pη : IsProbabilityMeasure η := (Lax641446Proofs.HistoryNoise.support (M:=M) k 0 js ξ pos).1
  let J := 2^(endSize k 0 pre)
  let m := 2^(nextSize k (endSize k 0 pre) s)
  let π := parentIndex k pre s
  let q := Lax641446.HistorySplit.split 0 pre (s::post) x.2
  let o := ending Fin.elim0 pre q.1
  let c := fun w => cell (nextNames o q.2.1) w
  let B := Lax641446.FrozenScoreExperiment.score Fin.elim0 js (j+1) x
  let source (t : ℕ) (r : Noise k 0 js) := base js t (j+1) (x,r)
  let F (t : ℕ) := Lax641446.HistoryGradients.lookup (source t) (fun _ => c) h
  have old_m (t : ℕ) : Measurable (source t) := by
    change Measurable (fun r : Noise k 0 js => B+prefixShift js t (x,r))
    apply Measurable.add measurable_const
    cases t with
    | zero => exact measurable_const
    | succ t =>
      apply measurable_pi_lambda
      intro w
      change Measurable (fun r : Noise k 0 js => shift Fin.elim0 js t x.2 r w)
      exact (Lax641446Proofs.HistoryNoise.measurable (M:=M) (k:=k) Fin.elim0 js t w).comp ((measurable_const (a:=x.2)).prodMk measurable_id)
  have mf (t : ℕ) : Measurable (F t) := lookup_m _ _ _ (old_m t) (fun _ => measurable_const) mh
  have bf (t : ℕ) (z) : |F t z|≤1 := indicator_bound _
  have earlier_reg := parent_regular π (ξ j) (pos j) (F j) (mf j) (bf j)
  have eJ : J=J-1+1 := by have : 0<J := Nat.pow_pos (by decide); omega
  have same (v : Vec m) : (∫ r, F (j+1) (r,v) ∂η) = ∫ r, withParent π (ξ j) (F j) (r,v) ∂η := by
    let obs (y : Score b) := indicator (h (fun w => B w+y w+v (c w)))
    have mo : Measurable obs := (measurable_of_finite indicator).comp (mh.comp (measurable_pi_lambda _ fun w => (measurable_const.add (measurable_pi_apply w)).add measurable_const))
    have sep := Lax641446Proofs.LevelNoise.integrated Fin.elim0 pre (s::post) x.2 ξ pos obs mo 1 (fun _ => indicator_bound _)
    apply sep.trans
    apply integral_congr_ae
    filter_upwards with r
    rw [relabel eJ (ξ j) (fun u => obs (Lax641446.LevelNoise.prior Fin.elim0 js x.2 r j+fun w => u (cell o w)))]
    apply integral_congr_ae
    filter_upwards with u
    apply congrArg (fun y : Score b => indicator (h y))
    funext w
    change B w+(Lax641446.LevelNoise.prior Fin.elim0 js x.2 r j w+u ((cell o w).cast eJ))+v (c w)=
      (B w+prefixShift js j (x,r) w)+(v (c w)+u (π (c w)))
    have par := (Lax641446Proofs.ScoreCells.refinement o (fun i => questions (q.2.1 i)) w).1
    have pa : π (c w)=(cell o w).cast eJ := congrArg (fun z : Fin J => z.cast eJ) par
    rw [pa,prefix_prior]
    ring
  change (∫ r, Lax641446.GradientAverages.atZero (ξ (j+1)) i (F (j+1)) r ∂η) =
    ∫ r, Lax641446.GradientAverages.atZero (ξ (j+1)) i (withParent π (ξ j) (F j)) r ∂η
  rw [←Lax641446Proofs.GradientAverages.exchange η _ (pos _) i _ (mf _) 1 (bf _),
    ←Lax641446Proofs.GradientAverages.exchange η _ (pos _) i _ earlier_reg.1 1 earlier_reg.2,funext same]

open Lax641446Proofs.ScoreErasureProduct

theorem derivative_regular {Ω : Type} [MeasurableSpace Ω] (ξ : ℝ) (pos : 0<ξ) (i : Fin n)
    (F : Ω × Vec n → ℝ) (mf : Measurable F) (bound : ∀ z, |F z|≤1) :
    Regular (Lax641446.GradientAverages.atZero ξ i F) := by
  obtain ⟨m,bd⟩ := Lax641446Proofs.GradientAverages.bounded ξ pos i F mf 1 zero_le_one bound
  exact ⟨m,_,bd⟩

theorem average_regular {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (η : Measure Y)
    [IsProbabilityMeasure η] {F : X × Y → ℝ} (r : Regular F) : Regular (fun x => ∫ y, F (x,y) ∂η) := by
  obtain ⟨m,C,bd⟩ := r
  exact ⟨m.stronglyMeasurable.integral_prod_right'.measurable,C,fun x =>
    (norm_integral_le_of_norm_le_const (μ:=η) (f:=fun y => F (x,y)) (C:=C) (Filter.Eventually.of_forall fun y => bd (x,y))).trans (by simp)⟩

private theorem grouped_average {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (η : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] {m n : ℕ} (π : Fin m → Fin n)
    (F : Fin m → X × Y → ℝ) (G : Fin n → X × Y → ℝ) (rf : ∀ u, Regular (F u)) (rg : ∀ i, Regular (G i)) :
    let error := fun x => Lax641446.ScoreStageOrientation.normOne (fun i =>
      Lax641446.ScoreStageOrientation.group π (fun u => ∫ r, F u (x,r) ∂η) i-∫ r, G i (x,r) ∂η)
    Integrable error μ ∧ (∫ x, error x ∂μ) ≤ ∫ z, ∑ i, |(∑ u, if π u=i then F u z else 0)-G i z| ∂μ.prod η := by
  classical
  let cell (i : Fin n) := Finset.univ.filter fun u => π u=i
  let d (i : Fin n) (z : X × Y) := (∑ u ∈ cell i, F u z)-G i z
  have it i : Integrable (d i) (μ.prod η) := (integrable_finsetSum _ fun u _ => (rf u).integrable _).sub ((rg i).integrable _)
  have id (i : Fin n) (x : X) :
      Lax641446.ScoreStageOrientation.group π (fun u => ∫ r, F u (x,r) ∂η) i-(∫ r, G i (x,r) ∂η)=∫ r, d i (x,r) ∂η := by
    have fi (u) : Integrable (fun r => F u (x,r)) η := ((rf u).comp (measurable_const.prodMk measurable_id)).integrable _
    have gi : Integrable (fun r => G i (x,r)) η := ((rg i).comp (measurable_const.prodMk measurable_id)).integrable _
    rw [show (∫ r, d i (x,r) ∂η)=(∫ r, ∑ u ∈ cell i, F u (x,r) ∂η)-∫ r, G i (x,r) ∂η from
      integral_sub (integrable_finsetSum _ fun u _ => fi u) gi,integral_finsetSum _ (fun u _ => fi u)]
    rfl
  dsimp only
  simp only [Lax641446.ScoreStageOrientation.normOne,id]
  have left := integrable_finsetSum Finset.univ (fun i _ => (it i).integral_prod_left.abs)
  refine ⟨left,?_⟩
  rw [integral_finsetSum _ (fun i _ => (it i).integral_prod_left.abs)]
  simp only [←Finset.sum_filter]
  change _≤∫ z, ∑ i, |d i z| ∂μ.prod η
  rw [integral_finsetSum _ (fun i _ => (it i).abs)]
  apply Finset.sum_le_sum
  intro i _
  rw [integral_prod _ (it i).abs]
  exact integral_mono (it i).integral_prod_left.abs (it i).abs.integral_prod_left (fun _ => abs_integral_le_integral_abs)

/--
---
conclusion: Lax641446.HistoryGradients.comparison
---
Represent each fine derivative by its parent-noise integral on the
same history as the coarse derivative. Group the children and move
the finite sum inside their common integral. The absolute value of the
conditional difference is at most the conditional absolute difference.
Integrate over the histories to recover the funded comparison.
-/
theorem comparison (H : Plan U k) (P : Sampler M k) (pre : List Stage) (s : Stage) (post : List Stage)
    (eq : H.history=pre++s::post) (erased : Option (Finset (Fin s.count))) (h : Score b → Bool) (mh : Measurable h) :
    let j := pre.length
    let c := refined (M:=M) (k:=k) H.history pre s post eq
    let π := parentIndex k pre s
    let fine := average H.radius (j+1) (base H.history (j+1) (j+1)) c h
    let old := average H.radius j (coarse H.history pre s post eq erased) (fun z w => π (c z w)) h
    let error := fun x => Lax641446.ScoreStageOrientation.normOne (fun i => Lax641446.ScoreStageOrientation.group π (fine x) i-old x i)
    Integrable error (Lax641446.FrozenScoreExperiment.law P 0 H.history) ∧
      (∫ x, error x ∂Lax641446.FrozenScoreExperiment.law P 0 H.history) ≤
      ∫ z, defect H.history pre s post eq erased (H.radius j) (H.radius (j+1)) h z ∂Lax641446.CumulativeComparison.law H P := by
  let js := H.history
  let j := pre.length
  let c := refined (M:=M) (k:=k) js pre s post eq
  let π := parentIndex k pre s
  let μ := Lax641446.FrozenScoreExperiment.law P 0 js
  let η := noiseLaw k 0 js H.radius
  have pos (i) := ((Lax641446Proofs.FundedHistory.stages H).2.2.2 i).1
  have pμ : IsProbabilityMeasure μ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 js).1
  have pη : IsProbabilityMeasure η := (Lax641446Proofs.HistoryNoise.support (M:=M) k 0 js H.radius pos).1
  have mc := Lax641446Proofs.HistoryProjection.facts H P pre s post eq erased (le_refl _)
  let F := Lax641446.HistoryGradients.lookup (base (M:=M) (k:=k) js j (j+1)) c h
  let G := Lax641446.HistoryGradients.lookup (coarse (M:=M) (k:=k) js pre s post eq erased) (fun z w => π (c z w)) h
  have mf : Measurable F := lookup_m _ _ _ (Lax641446Proofs.HistoryProjection.base_m H P j (j+1)) mc.2.1 mh
  have mg : Measurable G := lookup_m _ _ _ mc.1 (fun w => (measurable_of_finite π).comp (mc.2.1 w)) mh
  have me := parent_regular π (H.radius j) (pos j) F mf (fun _ => indicator_bound _)
  let DG i := Lax641446.GradientAverages.atZero (H.radius j) i G
  let DF i := Lax641446.GradientAverages.atZero (H.radius (j+1)) i (withParent π (H.radius j) F)
  have bound := grouped_average μ η π DF DG (fun u => derivative_regular _ (pos _) u _ me.1 me.2)
    (fun i => derivative_regular _ (pos _) i _ mg (fun _ => indicator_bound _))
  have same (x : Lax641446.FrozenScoreExperiment.Sample M k 0 js) (u) :
      average H.radius (j+1) (base js (j+1) (j+1)) c h x u=∫ r, DF u (x,r) ∂η :=
    parent_noise js pre s post eq H.radius pos h mh x u
  have allFine : average H.radius (j+1) (base js (j+1) (j+1)) c h = fun x u => ∫ r, DF u (x,r) ∂η := funext fun x => funext (same x)
  dsimp only
  rw [allFine]
  exact bound

end
end Lax641446Proofs.HistoryGradients
