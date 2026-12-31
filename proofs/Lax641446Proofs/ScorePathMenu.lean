import Lax641446.ScorePathMenu
import Lax641446Proofs.PrimaryScoreLaw
import Lax641446Proofs.PrefixLaws

namespace Lax641446Proofs.ScorePathMenu
open MeasureTheory Set Filter
open Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.WidthThreshold Lax641446.PrefixLaws
open Lax641446.FourCalibration hiding endpoints draw
open Lax641446.PrimaryScoreLaw Lax641446.ScorePathMenu
open Lax641446.FiniteWeights hiding mass
open scoped Classical
noncomputable section
variable {b : ℕ}

instance time_probability : IsProbabilityMeasure time := by
  constructor
  simp [time,Real.volume_Ioc]

instance data_probability (M : Tests b) (m : Mode M) : IsProbabilityMeasure (dataLaw M m) := by
  unfold dataLaw
  infer_instance

instance payload_probability (M : Tests b) (J : ℕ) (c : Option (Tag M J)) : IsProbabilityMeasure (payload M J c) := by
  cases c <;> apply data_probability

/--
---
conclusion: Lax641446.ScorePathMenu.distribution
---
Each tag carries its rationally weighted conditional path law. Evaluating
the sum on a rectangle whose first coordinate is a singleton deletes
every other term. Summing the tag probabilities gives total mass one.
-/
theorem distribution (M : Tests b) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    IsProbabilityMeasure (trial M J α h0 h1) ∧
    ∀ (c : Option (Tag M J)) (A : Set (Data b)), MeasurableSet A →
      trial M J α h0 h1 ({c} ×ˢ A) =
        ENNReal.ofReal ((labels M J α h0 h1).weight c) * payload M J c A := by
  let P := labels M J α h0 h1
  have mk (c : Option (Tag M J)) : Measurable (fun x : Data b => (c,x)) := measurable_const.prodMk measurable_id
  constructor
  · constructor
    simp only [trial,Measure.finsetSum_apply,Measure.smul_apply,Measure.map_apply (mk _) MeasurableSet.univ,
      Set.preimage_univ,measure_univ,smul_eq_mul,mul_one]
    exact (ENNReal.ofReal_sum_of_nonneg (fun i _ => P.nonnegative i)).symm.trans (by rw [P.total,ENNReal.ofReal_one])
  · intro c A ma
    rw [trial,Measure.finsetSum_apply,Finset.sum_eq_single c]
    · rw [Measure.smul_apply,Measure.map_apply (mk c) ((measurableSet_singleton c).prod ma),smul_eq_mul]
      have eq : (fun x : Data b => (c,x)) ⁻¹' ({c} ×ˢ A) = A := by ext; simp
      rw [eq]
    · intro d _ different
      rw [Measure.smul_apply,Measure.map_apply (mk d) ((measurableSet_singleton c).prod ma)]
      have eq : (fun x : Data b => (d,x)) ⁻¹' ({c} ×ˢ A) = ∅ := by ext; simp [different]
      simp [eq]
    · simp

/--
---
conclusion: Lax641446.ScorePathMenu.match_probability
---
A prescribed mode, descriptor and positive sign give one replacement
tag out of twice the menu size times the number of descriptors. The
continuous path data retain total mass one at that tag.
-/
theorem match_probability (M : Tests b) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (m : Mode M) (τ : Fin J → Bool) :
    (trial M J α h0 h1).real ({some (m,τ,true)} ×ˢ (Set.univ : Set (Data b))) =
      α/(2*modes M*2^J) := by
  rw [measureReal_def,(Lax641446.ScorePathMenu.distribution M J α h0 h1).2 _ _ MeasurableSet.univ,measure_univ,mul_one,
    ENNReal.toReal_ofReal ((labels M J α h0 h1).nonnegative _)]
  change α/(Fintype.card (Tag M J):ℝ) = _
  congr 1
  simp [Tag,Mode,modes]
  ring

private theorem preimage_positive {A D : Type} [Fintype A] [Fintype D] (P : Law A) (f : A → D) (d : D)
    (hd : 0 < (mapLaw P f).weight d) : ∃ a, 0 < P.weight a ∧ f a=d := by
  by_contra! none
  have zero (a : A) : (if f a=d then P.weight a else 0) = 0 := by
    by_cases eq : f a=d
    · rw [if_pos eq]
      exact le_antisymm (le_of_not_gt fun pos => none a pos eq) (P.nonnegative a)
    · exact if_neg eq
  change 0 < ∑ a, (if f a=d then P.weight a else 0) at hd
  simp [zero] at hd

private theorem ordered_hit (M : Tests b) (j : Ordered M) (p : Predicate b × Predicate b)
    (pos : 0 < (ordered M j).weight p) (w : Assignment b) : p.1 w = true → p.2 w = true := by
  let rest := sampled (fun i => M.system.law (j.2 i))
  obtain ⟨⟨a,t⟩,used,rfl⟩ := preimage_positive (joint (M.system.pair j.1) rest)
    (fun x => (conjunction (Fin.cons x.1.1 x.2),conjunction (Fin.cons x.1.2 x.2))) p pos
  have first : 0 < (M.system.pair j.1).weight a :=
    pos_of_mul_pos_left used (rest.nonnegative t)
  simp only [conjunction,decide_eq_true_eq,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
  rintro ⟨hd,tail⟩
  exact ⟨M.system.inclusion j.1 a.1 a.2 first w hd,tail⟩

private theorem positive_ae {D : Type} [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D] (P : Law D) :
    ∀ᵐ d ∂(pmf P).toMeasure, 0 < P.weight d := by
  apply ae_iff_of_countable.mpr
  intro d hd
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton d)] at hd
  exact lt_of_not_ge (fun hn => hd (ENNReal.ofReal_eq_zero.mpr hn))

private theorem segment (t l r : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (hl : |l| ≤ 1) (hr : |r| ≤ 1) :
    |(1-t)*l+t*r| ≤ 1 := by
  calc
    _ ≤ |(1-t)*l|+|t*r| := abs_add_le _ _
    _ ≤ (1-t)*1+t*1 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr t1),abs_of_nonneg t0]
      exact add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr t1)) (mul_le_mul_of_nonneg_left hr t0)
    _ = 1 := by ring

/--
---
conclusion: Lax641446.ScorePathMenu.oriented
---
The ordered conjunction sampler preserves inclusion at every assignment.
The half-erased amplitude lies between the two oriented unit endpoints,
and interpolation at the fresh uniform time stays in the unit interval.
-/
theorem oriented (M : Tests b) (m : Mode M) :
    ∀ᵐ x ∂dataLaw M m, ∀ (σ : Bool) (w : Assignment b),
      let y := endpoints M m σ x w
      |y.1| ≤ 1 ∧ |y.2| ≤ 1 ∧ 0 ≤ sign σ*(y.2-y.1) ∧ |path M m σ x w| ≤ 1 := by
  let R := (pmf (draw M m)).toMeasure
  let Q := amplitude.prod time
  have qa : ∀ᵐ z ∂Q, |z.1| ≤ 1 :=
    (Measure.quasiMeasurePreserving_fst (μ := amplitude) (ν := time)).ae Lax641446Proofs.PrimaryScoreLaw.amplitude_support
  have qt : ∀ᵐ z ∂Q, z.2 ∈ Ioc (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := amplitude) (ν := time)).ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := R) (ν := Q)).ae (positive_ae (draw M m)),
    (Measure.quasiMeasurePreserving_snd (μ := R) (ν := Q)).ae qa,
    (Measure.quasiMeasurePreserving_snd (μ := R) (ν := Q)).ae qt] with x used amp clock
  intro σ w
  have endpoints_ok : |(endpoints M m σ x w).1| ≤ 1 ∧ |(endpoints M m σ x w).2| ≤ 1 ∧
      0 ≤ sign σ*((endpoints M m σ x w).2-(endpoints M m σ x w).1) := by
    rcases m with v | ⟨j,o⟩ | side
    · cases σ <;> cases h : x.1.1 w <;> norm_num [endpoints,sign,Lax641446.FiniteWeights.indicator,h]
    · have ordered := ordered_hit M j x.1 used w
      cases o <;> cases σ <;> cases h : x.1.1 w <;> cases h' : x.1.2 w <;>
        simp_all [endpoints,sign,Lax641446.FiniteWeights.indicator]
    · obtain ⟨lower,upper⟩ := abs_le.mp amp
      cases side <;> cases σ <;> cases h : x.1.1 w <;>
        simp [endpoints,sign,Lax641446.FiniteWeights.indicator,h,amp] <;> linarith
  exact ⟨endpoints_ok.1,endpoints_ok.2.1,endpoints_ok.2.2,
    segment _ _ _ clock.1.le clock.2 endpoints_ok.1 endpoints_ok.2.1⟩

end
end Lax641446Proofs.ScorePathMenu
