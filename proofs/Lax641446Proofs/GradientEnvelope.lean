import Lax641446.GradientEnvelope
import Lax641446Proofs.GradientChain
import Lax641446Proofs.SharedStages

namespace Lax641446Proofs.GradientEnvelope
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.PrimaryHistories Lax641446.ScoreCapture Lax641446.FormulaCapture
open Lax641446.FormulaComparisons Lax641446.ScoreAmplitudeBounds Lax641446.ScoreMarginals
open Lax641446.ScoreStageOrientation Lax641446.GradientChain Lax641446.PrimaryPresentations
open Lax641446.GradientEnvelope Lax641446.FiniteWeights Lax641446Proofs.ScoreErasureProduct
open scoped Classical
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters}

private instance primaryPr (P : Sampler M k) (js : List Stage) (c : Coord (halves js)) : IsProbabilityMeasure (raw P.primary c) := by
  rcases c with ⟨i,d⟩; cases d <;> dsimp only [raw,field] <;> infer_instance

theorem conditional_reg (H : Plan U k) (P : Sampler M k) (S : Finset (Coord (halves H.history)))
    (f : Lax641446.FrozenScoreExperiment.Sample M k 0 H.history → ℝ) (rf : Regular f) : Regular (conditional H P S f) := by
  let μ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  have pμ : IsProbabilityMeasure μ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  exact Lax641446Proofs.ScoreMarginals.regular_reveal _ S (Lax641446Proofs.HistoryGradients.average_regular μ (rf.comp (Lax641446Proofs.PrimaryHistories.coupling P H.history).measurable))

private theorem conditional_mean (H : Plan U k) (P : Sampler M k) (S : Finset (Coord (halves H.history)))
    (f : Lax641446.FrozenScoreExperiment.Sample M k 0 H.history → ℝ) (rf : Regular f) :
    (∫ x, conditional H P S f x ∂Measure.pi (raw P.primary))=∫ y, f y ∂Lax641446.FrozenScoreExperiment.law P 0 H.history := by
  let μ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  have pμ : IsProbabilityMeasure μ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  let η := raw (h:=halves H.history) P.primary
  have mp := Lax641446Proofs.PrimaryHistories.coupling P H.history
  have reg := rf.comp mp.measurable
  apply (Lax641446Proofs.ScoreMarginals.expectation η S (Lax641446Proofs.HistoryGradients.average_regular μ reg)).trans
  apply (integral_prod _ (reg.integrable ((Measure.pi η).prod μ))).symm.trans
  exact Lax641446Proofs.PrimaryPresentations.pushed mp f rf.1

private theorem mono_conditional (H : Plan U k) (P : Sampler M k) (S : Finset (Coord (halves H.history)))
    (f g : Lax641446.FrozenScoreExperiment.Sample M k 0 H.history → ℝ) (rf : Regular f) (rg : Regular g)
    (le : ∀ x, f x≤g x) (x : Labels b k H.history) : conditional H P S f x≤conditional H P S g x := by
  let μ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  have pμ : IsProbabilityMeasure μ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  let η := raw (h:=halves H.history) P.primary
  have mp := (Lax641446Proofs.PrimaryHistories.coupling P H.history).measurable
  have av {v} (r : Regular v) := Lax641446Proofs.HistoryGradients.average_regular μ (r.comp mp)
  have sp : Measurable (fun y : Labels b k H.history => splice S x y) := (Lax641446Proofs.ScoreMarginals.measurable_splice S).comp (measurable_const.prodMk measurable_id)
  apply integral_mono (((av rf).comp sp).integrable (Measure.pi η)) (((av rg).comp sp).integrable (Measure.pi η))
  intro y
  have row : Measurable (rebuild (M:=M) H.history (splice S x y)) := mp.comp ((measurable_const (a:=splice S x y)).prodMk measurable_id)
  exact integral_mono ((rf.comp row).integrable μ) ((rg.comp row).integrable μ) (fun _ => le _)

private theorem norm_step {m n : ℕ} (π : Fin m → Fin n) (f : Fin m → ℝ) (p : Fin n → ℝ) :
    normOne p≤normOne f+normOne (fun i => group π f i-p i) := by
  let cell (i : Fin n) := Finset.univ.filter (fun u => π u=i)
  have abs_sum i : |group π f i|≤∑ u ∈ cell i, |f u| := Finset.abs_sum_le_sum_abs ..
  have per i : |p i|≤(∑ u ∈ cell i, |f u|)+|group π f i-p i| := by
    have tri := abs_sub_abs_le_abs_sub (p i) (group π f i)
    rw [abs_sub_comm] at tri
    linarith only [tri,abs_sum i]
  have sums := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => per i)
  rw [Finset.sum_add_distrib] at sums
  have regroup : (∑ i, ∑ u ∈ cell i, |f u|)=∑ u, |f u| := by
    simp only [cell,Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  rwa [regroup] at sums

private theorem through {N : ℕ} (a : Fin (N+1) → ℝ) (e : Fin N → ℝ) (nn : ∀ i, 0≤e i)
    (step : ∀ i : Fin N, a i.castSucc≤a i.succ+e i) (t : Fin (N+1)) : a t≤a (Fin.last N)+∑ i, e i := by
  induction N with
  | zero =>
    have eq : t=Fin.last 0 := Fin.ext (by simp)
    rw [eq]; simp
  | succ n ih =>
    refine Fin.lastCases ?_ (fun i => ?_) t
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => nn i)
    · have old := ih (fun j => a j.castSucc) (fun j => e j.castSucc) (fun j => nn j.castSucc) (fun j => step j.castSucc) i
      have next := step (Fin.last n)
      rw [Fin.sum_univ_castSucc]
      change a (Fin.last n).castSucc≤a (Fin.last (n+1))+e (Fin.last n) at next
      linarith only [old,next]

private theorem regular_abs {X : Type} [MeasurableSpace X] {f : X → ℝ} (r : Regular f) : Regular (fun x => |f x|) := by
  obtain ⟨m,C,bd⟩ := r
  exact ⟨continuous_abs.measurable.comp m,C,fun x => (abs_abs _).le.trans (bd x)⟩

private theorem regular_add {X : Type} [MeasurableSpace X] {f g : X → ℝ} (rf : Regular f) (rg : Regular g) : Regular (fun x => f x+g x) := by
  obtain ⟨mf,C,h⟩ := rf
  obtain ⟨mg,D,k⟩ := rg
  exact ⟨mf.add mg,C+D,fun x => (abs_add_le ..).trans (add_le_add (h x) (k x))⟩

theorem norm_regular {X : Type} [MeasurableSpace X] {n : ℕ} (f : X → Fin n → ℝ) (rf : ∀ i, Regular (fun x => f x i)) :
    Regular (fun x => normOne (f x)) := Lax641446Proofs.ScoreMarginals.reg_sum _ _ (fun i _ => regular_abs (rf i))

private theorem error_regular {X : Type} [MeasurableSpace X] {m n : ℕ} (π : Fin m → Fin n)
    (f : X → Fin m → ℝ) (g : X → Fin n → ℝ) (rf : ∀ i, Regular (fun x => f x i)) (rg : ∀ i, Regular (fun x => g x i)) :
    Regular (fun x => normOne (fun i => group π (f x) i-g x i)) :=
  norm_regular _ fun i => (Lax641446Proofs.ScoreMarginals.reg_sum (Finset.univ.filter (fun u => π u=i)) _ (fun u _ => rf u)).sub (rg i)

/--
---
conclusion: Lax641446.GradientEnvelope.means
---
At each history the parent norm is at most the fine norm plus their
grouping error. Iteration bounds every norm at once by the terminal
norm plus the sum of all errors. Condition this bound on the background
common to all amplitudes, then take the finite maximum. Restoring the
frozen and live primary slots preserves the history law, so integration
recovers the terminal and stage budgets. Conditioning on the frozen
coordinates once more preserves the mean.
-/
theorem means {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (low : Estimates Z.plan (Z.tests F) h ν) :
    let H := Z.plan
    let P := (Z.tests F).sampler
    let μ := Measure.pi (raw (h:=halves H.history) P.primary)
    let u := upper H P h
    let v := outer H P h
    Measurable u ∧ Measurable v ∧ Integrable u μ ∧ Integrable v μ ∧
      (∀ x, 0≤u x ∧ 0≤v x) ∧ (∫ x, v x ∂μ)=(∫ x, u x ∂μ) ∧
      (∫ x, u x ∂μ)≤(Lax641446.FormulaSchedule.T q+1)*ν := by
  let H := Z.plan
  let P := (Z.tests F).sampler
  let N := Z.calibration.stages
  let η := raw (h:=halves H.history) P.primary
  let μ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let S := background (Lax641446.SharedStages.exterior H.history)
  have pμ : IsProbabilityMeasure μ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  let K := vector (M:=(Z.tests F).M) H h
  obtain ⟨d,last,cost,_⟩ := Lax641446Proofs.GradientChain.orientation Z F h mh ν low
  let a (t : Fin (N+1)) (y) := normOne (K t.val y)
  let e (j : Fin N) (y) := normOne (fun i => group (d j).parent (K (j.val+1) y) i-K j.val y i)
  let top (y) := a (Fin.last N) y+∑ j, e j y
  have rg (t) (i) := Lax641446Proofs.GradientChain.vector_regular H P h mh t i
  have ra (t : Fin (N+1)) : Regular (a t) := norm_regular _ (rg t.val)
  have re (j : Fin N) : Regular (e j) := error_regular _ _ _ (rg (j.val+1)) (rg j.val)
  have rs := Lax641446Proofs.ScoreMarginals.reg_sum Finset.univ e fun j _ => re j
  have rt : Regular top := regular_add (ra (Fin.last N)) rs
  have nonneg (t) (y) : 0≤a t y := Finset.sum_nonneg fun i _ => abs_nonneg _
  have step (t : Fin (N+1)) (y) : a t y≤top y := through (fun i => a i y) (fun i => e i y)
    (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun j => norm_step (d j).parent _ _) t
  let A t := conditional H P S (a t)
  let D := conditional H P S top
  have rA (t) : Regular (A t) := conditional_reg H P S _ (ra t)
  have rD : Regular D := conditional_reg H P S _ rt
  have sup (x : Labels (Z.tests F).bits Z.calibration.common.queries H.history) : upper H P h x≤D x :=
    Finset.sup'_le _ _ fun t _ => mono_conditional H P S _ _ (ra t) rt (step t) x
  have nu0 (x) : 0≤upper H P h x := by
    have lo : 0≤A 0 x := integral_nonneg fun _ => integral_nonneg fun _ => nonneg 0 _
    exact lo.trans (Finset.le_sup' (fun t => A t x) (Finset.mem_univ 0))
  have ru : Regular (upper H P h) := by
    obtain ⟨C,bd⟩ := rD.2
    have same : upper H P h = Finset.univ.sup' Finset.univ_nonempty A := funext fun _ => (Finset.sup'_apply ..).symm
    refine ⟨same ▸ Finset.measurable_sup' Finset.univ_nonempty (fun t _ => (rA t).1),C,fun x => ?_⟩
    rw [abs_of_nonneg (nu0 x)]
    exact (sup x).trans ((le_abs_self _).trans (bd x))
  have rv : Regular (outer H P h) := Lax641446Proofs.ScoreMarginals.regular_reveal η (fixed H.history) ru
  refine ⟨ru.1,rv.1,ru.integrable _,rv.integrable _,fun x => ⟨nu0 x,integral_nonneg fun _ => nu0 _⟩,
    Lax641446Proofs.ScoreMarginals.expectation η (fixed H.history) ru,?_⟩
  apply (integral_mono (ru.integrable _) (rD.integrable _) sup).trans
  rw [show (∫ x, D x ∂Measure.pi η)=∫ y, top y ∂μ from conditional_mean H P S top rt,
    integral_add ((ra (Fin.last N)).integrable μ) (rs.integrable μ),integral_finsetSum _ (fun j _ => (re j).integrable μ)]
  have paid := Finset.sum_le_sum (s:=Finset.univ) fun j _ => (cost j (K j.val) (Or.inl rfl)).2
  have n0 : (N:ℝ)≠0 := by exact_mod_cast Z.calibration.stages_pos.ne'
  change (∑ j, ∫ y, e j y ∂μ)≤∑ _ : Fin N, ν/N at paid
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at paid
  rw [show (N:ℝ)*(ν/N)=ν by field_simp] at paid
  change (∫ y, a (Fin.last N) y ∂μ)≤Lax641446.FormulaSchedule.T q*ν at last
  linarith only [last,paid]

theorem reveal_splice {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, MeasurableSpace (X i)]
    (μ : (i : ι) → Measure (X i)) {S T : Finset ι} (incl : S⊆T) (f : ((i : ι) → X i) → ℝ) (x y : (i : ι) → X i) :
    reveal μ S f (splice T x y)=reveal μ S f x := by
  apply integral_congr_ae
  filter_upwards with z
  apply congrArg f
  funext i
  by_cases m : i∈S
  · simp only [splice,if_pos m,if_pos (incl m)]
  · simp only [splice,if_neg m]

/--
---
conclusion: Lax641446.GradientEnvelope.cutoff
---
Apply Markov's inequality to each of the two nonnegative conditional
quantities and take the union of the exceptional events. Splicing
unrevealed coordinates affects neither the maximum of the background
averages nor its average on the frozen slots. Thus the clipping event
is fixed when resampling outside the common background.
-/
theorem cutoff {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (low : Estimates Z.plan (Z.tests F) h ν)
    (B : ℝ) (hB : 0<B) :
    let H := Z.plan
    let P := (Z.tests F).sampler
    let μ := Measure.pi (raw (h:=halves H.history) P.primary)
    let A := kept H P h B
    MeasurableSet A ∧ μ.real Aᶜ ≤ 2*(Lax641446.FormulaSchedule.T q+1)*ν/B ∧
      ∀ x y, splice (background (Lax641446.SharedStages.exterior H.history)) x y ∈ A ↔ x ∈ A := by
  let H := Z.plan
  let P := (Z.tests F).sampler
  let u := upper H P h
  let v := outer H P h
  let η := raw (h:=halves H.history) P.primary
  let μ := Measure.pi η
  let S := background (Lax641446.SharedStages.exterior H.history)
  obtain ⟨mu,mv,iu,iv,nn,eq,bd⟩ := means Z F h mh ν low
  refine ⟨(measurableSet_le mu measurable_const).inter (measurableSet_le mv measurable_const),?_,?_⟩
  · let A := kept H P h B
    have incl : Aᶜ ⊆ {x | B≤u x}∪{x | B≤v x} := by
      intro x hx
      change ¬ (u x≤B ∧ v x≤B) at hx
      change B≤u x ∨ B≤v x
      by_cases le : u x≤B
      · exact Or.inr (le_of_not_ge fun hh => hx ⟨le,hh⟩)
      · exact Or.inl (le_of_not_ge le)
    have mas := (measureReal_mono (μ:=μ) incl).trans (measureReal_union_le _ _)
    have nu := mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=u) (Filter.Eventually.of_forall fun x => (nn x).1) iu B
    have nv := mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=v) (Filter.Eventually.of_forall fun x => (nn x).2) iv B
    have sum := mul_le_mul_of_nonneg_left mas hB.le
    rw [mul_add] at sum
    apply (le_div_iff₀ hB).mpr
    linarith only [nu,nv,sum,eq,bd]
  · intro x y
    have inc : fixed H.history ⊆ S := Finset.subset_union_right
    have vu : v (splice S x y)=v x := reveal_splice η inc u x y
    have uu : u (splice S x y)=u x := by
      unfold u upper Lax641446.GradientEnvelope.conditional
      apply congrArg (Finset.univ.sup' Finset.univ_nonempty)
      funext t
      exact reveal_splice η (Finset.Subset.refl S) _ x y
    change u (splice S x y)≤B ∧ v (splice S x y)≤B ↔ u x≤B ∧ v x≤B
    rw [uu,vu]

end
end Lax641446Proofs.GradientEnvelope
