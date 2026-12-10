import Lax641446.EmpiricalGradients
import Lax641446Proofs.FineAmplitude

namespace Lax641446Proofs.EmpiricalGradients
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.SharedSlotPath Lax641446.GradientChain Lax641446.FineAmplitude
open Lax641446.EmpiricalGradients Lax641446.ScoreStageOrientation Lax641446.FiniteWeights
open Lax641446Proofs.ScoreErasureProduct
open scoped Classical
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

private def bit (D : Test H M) (i : Fin D.count) (x : History H M) (u : Fin (count k H.history (D.pre.length+1))) : ℝ :=
  if (sample D i x).2.1=none then indicator (hit D i x u) else 0

private theorem bit_one (D : Test H M) (i : Fin D.count) (x : History H M) (u) : bit D i x u≤1 := by
  unfold bit
  split
  · cases hit D i x u <;> norm_num [indicator]
  · norm_num

private theorem bit_at (D : Test H M) (i : Fin D.count) (x : History H M) (w : Assignment b) :
    bit D i x (Lax641446.HistoryPath.address H.history (D.pre.length+1) x w)=
      indicator (Lax641446.MarkedTrials.sharedHit w (sample D i x)) := by
  unfold bit Lax641446.MarkedTrials.sharedHit
  rw [Lax641446Proofs.SharedSlotPath.cells]
  cases (sample D i x).2.1 <;> simp [indicator]

private theorem off (D : Test H M) (n r : ℕ) (eq : n+r=D.count) (x : History H M) (u)
    (good : x∉event D n r eq u) : (∑ i, bit D i x u)≤2*D.count*M.p := by
  by_cases realized : ∃ w : Assignment b, Lax641446.HistoryPath.address H.history (D.pre.length+1) x w=u
  · obtain ⟨w,rfl⟩ := realized
    let samples := fun v : Fin (n+r) => sample D (v.cast eq) x
    have unmarked : samples∉Lax641446.MarkedTrials.marked M k (2^(endSize k 0 D.pre)) n r D.stage.rate w :=
      fun yes => good ⟨w,rfl,yes⟩
    have small : ¬ (2*(n+r:ℕ)*M.p<Lax641446.ScoreMarking.count (fun _ => Lax641446.MarkedTrials.sharedHit w) samples) :=
      fun more => unmarked (Or.inr more)
    have reindex := (finCongr eq).sum_comp (fun i => indicator (Lax641446.MarkedTrials.sharedHit w (sample D i x)))
    rw [show (∑ i, bit D i x (Lax641446.HistoryPath.address H.history (D.pre.length+1) x w))=_ from
      Finset.sum_congr rfl fun i _ => bit_at D i x w,←reindex]
    exact (le_of_not_gt small).trans_eq (congrArg (fun m : ℕ => 2*(m:ℝ)*M.p) eq)
  · have empty (i) : hit D i x u=false := by
      simp only [hit,decide_eq_false_iff_not]
      exact fun ⟨w,hw,_⟩ => realized ⟨w,hw⟩
    have zero (i) : bit D i x u=0 := by simp [bit,empty,indicator]
    simp only [zero,Finset.sum_const_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (pow_nonneg M.honest_pos.le _)

theorem event_m (D : Test H M) (P : Sampler M k) (n r : ℕ) (eq : n+r=D.count) (u) :
    MeasurableSet (event D n r eq u) := by
  unfold event
  simp only [Set.ofPred_exists,Set.ofPred_and]
  apply MeasurableSet.iUnion
  intro w
  apply (measurableSet_eq_fun (Lax641446Proofs.AmplitudeVariation.address_m _ _ w) measurable_const).inter
  exact (measurable_pi_lambda _ (fun v => Lax641446Proofs.AmplitudeVariation.sample_m D P (v.cast eq)))
    (Lax641446Proofs.MarkedTrials.marked_m M k _ n r D.stage.rate w)

private theorem point (D : Test H M) (n r : ℕ) (eq : n+r=D.count) (h : Score b → Bool) (x : History H M) :
    let K := vector (M:=M) H h (D.pre.length+1) x
    (∑ i, weighted D i h x) ≤
      D.count*(2*M.p*normOne K+∑ u, (event D n r eq u).indicator (fun y => |vector (M:=M) H h (D.pre.length+1) y u|) x) := by
  let K := vector (M:=M) H h (D.pre.length+1) x
  let E := event D n r eq
  let rest := fun u => (E u).indicator (fun y => |vector (M:=M) H h (D.pre.length+1) y u|) x
  have amt (i) : weighted D i h x=∑ u, bit D i x u * |K u| := by
    by_cases sh : (sample D i x).2.1=none <;> simp [weighted,Lax641446.SharedConditioning.tagged,bit,Lax641446.AmplitudeVariation.mass,sh,K]
  have cell (u) : (∑ i, bit D i x u) * |K u| ≤ D.count*(2*M.p * |K u|+rest u) := by
    by_cases bad : x∈E u
    · have all := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin D.count) _ => bit_one D i x u)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at all
      have pay : 0 ≤ 2*M.p * |K u| := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg M.honest_pos.le _)) (abs_nonneg _)
      have one : rest u=|K u| := Set.indicator_of_mem bad _
      rw [one]
      exact (mul_le_mul_of_nonneg_right all (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left pay) (Nat.cast_nonneg _))
    · have zero : rest u=0 := Set.indicator_of_notMem bad _
      rw [zero,add_zero]
      exact (mul_le_mul_of_nonneg_right (off D n r eq x u bad) (abs_nonneg _)).trans_eq (by ring)
  dsimp only
  simp_rw [amt]
  rw [Finset.sum_comm]
  calc
    _ = ∑ u, (∑ i, bit D i x u) * |K u| := Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm
    _ ≤ ∑ u, D.count*(2*M.p * |K u|+rest u) := Finset.sum_le_sum (fun u _ => cell u)
    _ = _ := by simp only [←Finset.mul_sum,Finset.sum_add_distrib,normOne,K,rest,E]

/--
---
conclusion: Lax641446.EmpiricalGradients.sum
---
Sum the slot contributions cell by cell. A realized cell has the
shared-hit count of each of its assignments. An empty cell contributes
no shared hits. Apply the empirical bound on every unmarked cell,
and bound the count by the number of slots on each marked cell. Integrate
the resulting inequality over the full paired history.
-/
theorem sum (D : Test H M) (P : Sampler M k) (n r : ℕ) (eq : n+r=D.count) (h : Score b → Bool) (mh : Measurable h) :
    let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
    let K := vector (M:=M) H h (D.pre.length+1)
    (∑ i, ∫ y, weighted D i h y ∂ρ) ≤
      D.count*(2*M.p*(∫ y, normOne (K y) ∂ρ)+∑ u, ∫ y in event D n r eq u, |K y u| ∂ρ) := by
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  have pρ : IsProbabilityMeasure ρ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  let K := vector (M:=M) H h (D.pre.length+1)
  let E := event D n r eq
  have wi i := (Lax641446Proofs.FineAmplitude.weighted_regular D P i h mh).integrable ρ
  have kreg u := Lax641446Proofs.GradientChain.vector_regular H P h mh (D.pre.length+1) u
  have total := (Lax641446Proofs.GradientEnvelope.norm_regular K kreg).integrable ρ
  let rest := fun u => (E u).indicator (fun x => |K x u|)
  have mi (u) : Integrable (rest u) ρ := ((kreg u).integrable ρ).abs.indicator (event_m D P n r eq u)
  have fin := integrable_finsetSum Finset.univ (fun u _ => mi u)
  have whole := integral_mono (integrable_finsetSum Finset.univ (fun i _ => wi i))
    (((total.const_mul (2*M.p)).add fin).const_mul (D.count:ℝ)) (point D n r eq h)
  rw [integral_finsetSum _ (fun i _ => wi i),integral_const_mul] at whole
  simp only [Pi.add_apply] at whole
  rw [integral_add (total.const_mul _) fin,integral_const_mul,
    integral_finsetSum _ (fun u _ => mi u)] at whole
  dsimp only
  have restrict (u) : (∫ y, rest u y ∂ρ)=∫ y in E u, |K y u| ∂ρ := integral_indicator (event_m D P n r eq u)
  simp only [restrict] at whole
  exact whole

end
end Lax641446Proofs.EmpiricalGradients
