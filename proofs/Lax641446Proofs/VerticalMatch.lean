import Lax641446.VerticalMatch
import Lax641446Proofs.ForcedMatchCost

namespace Lax641446Proofs.VerticalMatch
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.GradientChain Lax641446.FormulaComparisons Lax641446.ScorePathMenu
open Lax641446.SharedSlotPath Lax641446.AdaptiveSlot Lax641446.MarkedTrials Lax641446.MatchedGradients
open Lax641446.FiniteWeights Lax641446.PrimaryHistories Lax641446.WidthThreshold Lax641446.ScoreStageOrientation
open Lax641446.VerticalMatch Lax641446Proofs.ScoreErasureProduct
noncomputable section
open scoped Classical
variable {b k n r : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

theorem representative_m (D : Test H M) (c) :
    Measurable (fun x : History H M => representative D x c) := by
  let select := fun A : Assignment b → Fin (count k H.history (D.pre.length+1)) =>
    if yes : ∃ w, A w=c then yes.choose else fun _ => false
  exact (measurable_of_finite select).comp (measurable_pi_lambda _ (fun w => Lax641446Proofs.AmplitudeVariation.address_m H.history (D.pre.length+1) w))

theorem hit_m (D : Test H M) (P : Sampler M k) (i : Fin D.count) (c) :
    Measurable (fun x => Lax641446.VerticalMatch.hit D i x c) := by
  let program := fun x : History H M => (sample D i x).2.2.1.1
  have mp : Measurable program := measurable_fst.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (Lax641446Proofs.AmplitudeVariation.sample_m D P i))))
  exact (measurable_of_finite (fun y : Lax641446.ScoreCells.Program b k × Assignment b => y.1.eval y.2)).comp (mp.prodMk (representative_m D c))

theorem mass_regular (D : Test H M) (P : Sampler M k) (i : Fin D.count) (h : Score b → Bool) (mh : Measurable h) :
    Regular (mass D i h) := by
  apply Lax641446Proofs.ScoreMarginals.reg_sum Finset.univ
  intro c _
  have K := Lax641446Proofs.GradientChain.vector_regular H P h mh (D.pre.length+1) c
  have B := Lax641446Proofs.PrimaryHistories.boolean_regular _ (hit_m D P i c)
  refine ⟨(continuous_abs.measurable.comp K.1).mul B.1,K.2.choose,fun x => ?_⟩
  cases e : Lax641446.VerticalMatch.hit D i x c
  · simp only [e,indicator,Bool.false_eq_true,if_false,mul_zero,abs_zero]
    exact (abs_nonneg _).trans (K.2.choose_spec x)
  · simp only [e,indicator,if_true,mul_one,abs_abs]
    exact K.2.choose_spec x

theorem marked_regular (D : Test H M) (P : Sampler M k) (cnt : n+r=D.count) (h : Score b → Bool) (mh : Measurable h) :
    Regular (markedMass D cnt h) := by
  apply Lax641446Proofs.ScoreMarginals.reg_sum Finset.univ
  intro c _
  let E := Lax641446.EmpiricalGradients.event D n r cnt c
  have K := Lax641446Proofs.GradientChain.vector_regular H P h mh (D.pre.length+1) c
  refine ⟨(continuous_abs.measurable.comp K.1).indicator (Lax641446Proofs.EmpiricalGradients.event_m D P n r cnt c),K.2.choose,fun x => ?_⟩
  by_cases e : x∈E
  · rw [Set.indicator_of_mem e,abs_abs]; exact K.2.choose_spec x
  · rw [Set.indicator_of_notMem e,abs_zero]; exact (abs_nonneg _).trans (K.2.choose_spec x)

private theorem algebra (D : Test H M) (cnt : n+r=D.count) (v : Vertical M) (σ : History H M → Descriptor D)
    (h : Score b → Bool) (x : History H M) (β : ℝ) :
    ((∑ i : Fin n, let a := (i.castAdd r).cast cnt
                   matched D a (.inl v) σ (mass D a h) x)/n)/β =
      ∑ c, |vector (M:=M) H h (D.pre.length+1) x c| *(frequency D cnt x (verticalHit v (σ x) (representative D x c))/β) := by
  let idx := fun i : Fin n => (i.castAdd r).cast cnt
  let K := vector (M:=M) H h (D.pre.length+1) x
  let bit := fun (i : Fin n) c => indicator (verticalHit v (σ x) (representative D x c) (sample D (idx i) x))
  have each (i : Fin n) : matched D (idx i) (.inl v) σ (mass D (idx i) h) x=∑ c, |K c| *bit i c := by
    by_cases e : (sample D (idx i) x).2.1=some (.inl v,σ x,true)
    · rw [matched,if_pos e]
      apply Finset.sum_congr rfl
      intro c _
      change _*_=|K c| *indicator (decide ((sample D (idx i) x).2.1=some (.inl v,σ x,true)) && _)
      rw [decide_eq_true e,Bool.true_and]
      rfl
    · rw [matched,if_neg e]
      symm
      apply Finset.sum_eq_zero
      intro c _
      change _*indicator (decide ((sample D (idx i) x).2.1=some (.inl v,σ x,true)) && _)=0
      rw [decide_eq_false e,Bool.false_and]
      simp [indicator]
  change ((∑ i, matched D (idx i) (.inl v) σ (mass D (idx i) h) x)/n)/β=∑ c, |K c| *(((∑ i, bit i c)/n)/β)
  simp only [each,Finset.sum_comm (f:=fun (i : Fin n) c => |K c| *bit i c),←Finset.mul_sum,Finset.sum_div,mul_div_assoc]

/--
---
conclusion: Lax641446.VerticalMatch.conditional
---
Apply the exact full-state forcing identity with all primary labels
fixed. The observable sums the absolute fine gradients hit by the
first fresh endpoint. Interchange the finite slot and cell sums.
Dividing by the matching probability gives the actual hit-match
frequency in each cell, to which the empirical inequality applies.
-/
theorem conditional (D : Test H M) (P : Sampler M k) (cnt : n+r=D.count) (hn : 0<n) (v : Vertical M)
    (σ : History H M → Descriptor D) (ms : Measurable σ)
    (stable : ∀ (i : Fin n) y z, σ (Lax641446.RedrawnSlot.redraw D ((i.castAdd r).cast cnt) (y,z))=σ y)
    (h : Score b → Bool) (mh : Measurable h) (pos : 0<beta M (2^(endSize k 0 D.pre)) D.stage.rate) (x : Labels b k H.history) :
    let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
    let β := beta M (2^(endSize k 0 D.pre)) D.stage.rate
    let y := rebuild (M:=M) H.history x
    forced D P cnt v σ h x≤∫ z, 2*target M v*normOne (vector (M:=M) H h (D.pre.length+1) (y z))+
      (1/β)*markedMass D cnt h (y z) ∂ρ := by
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let β := beta M (2^(endSize k 0 D.pre)) D.stage.rate
  let idx := fun i : Fin n => (i.castAdd r).cast cnt
  let y := rebuild (M:=M) H.history x
  let G := fun i z => matched D (idx i) (.inl v) σ (mass D (idx i) h) (y z)
  let Z := fun (i : Fin n) (z : History H M × Fresh b k) => mass D (idx i) h (Lax641446.AdaptiveSlot.draw D (idx i) (.inl v) σ (y z.1) z.2)
  have pr : IsProbabilityMeasure ρ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  have my : Measurable y := (Lax641446Proofs.PrimaryHistories.coupling P H.history).measurable.comp (measurable_const.prodMk measurable_id)
  have rf i := mass_regular D P (idx i) h mh
  have gi i : Integrable (G i) ρ := ((Lax641446Proofs.AdaptiveSlot.matched_regular D P (idx i) (.inl v) σ ms _
    (rf i).1 (rf i).2.choose (rf i).2.choose_spec).comp my).integrable _
  have link i : (∫ z, G i z ∂ρ)=β*(∫ z, Z i z ∂ρ.prod (freshLaw P (.inl v))) :=
    Lax641446Proofs.AdaptiveSlot.expectation D P (idx i) (.inl v) σ ms (stable i) _ (rf i).1 (rf i).2.choose (rf i).2.choose_spec x
  have eq : forced D P cnt v σ h x=∫ z, ((∑ i, G i z)/n)/β ∂ρ := by
    change (∑ i, ∫ z, Z i z ∂ρ.prod (freshLaw P (.inl v)))/n=_
    rw [integral_div,integral_div,integral_finsetSum _ (fun i _ => gi i)]
    simp only [link,←Finset.mul_sum]
    have nz : β≠0 := ne_of_gt pos
    simp [div_eq_mul_inv,mul_left_comm,mul_comm,nz]
  have ri := ((Lax641446Proofs.GradientEnvelope.norm_regular _ (Lax641446Proofs.GradientChain.vector_regular H P h mh (D.pre.length+1))).comp my).integrable ρ
  have mi := ((marked_regular D P cnt h mh).comp my).integrable ρ
  rw [eq]
  apply integral_mono (((integrable_finsetSum Finset.univ (fun i _ => gi i)).div_const _).div_const _) ((ri.const_mul _).add (mi.const_mul _))
  intro z
  exact (algebra D cnt v σ h (y z) β).le.trans (Lax641446Proofs.MatchedGradients.hit D cnt hn h mh (y z) v (σ (y z)) pos)
end
end Lax641446Proofs.VerticalMatch
