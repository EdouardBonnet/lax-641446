import Lax641446.ConditionalSlot
import Lax641446Proofs.UniformMixtures

namespace Lax641446Proofs.ConditionalSlot
open MeasureTheory Lax641446.ScoreCells Lax641446.PresentedTrials
open Lax641446.ScorePathMenu Lax641446.PrimaryScoreLaw Lax641446.ExteriorSelection
open Lax641446.FourCalibration Lax641446.PrefixLaws Lax641446.UniformMixtures
open Lax641446.ConditionalSlot
noncomputable section
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false

variable {I J X Y : Type} [Fintype I] [Fintype J] [MeasurableSpace X] [MeasurableSpace Y]

theorem fst [Nonempty J] (μ : I → Measure X) :
    mix (fun z : I × J => μ z.1)=mix μ := by
  ext s _
  simp only [UniformMixtures.apply,Fintype.sum_prod_type,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  rw [ENNReal.mul_inv (by simp) (by simp),←Finset.mul_sum,mul_assoc,←mul_assoc
    (Fintype.card J:ℝ≥0∞)⁻¹,ENNReal.inv_mul_cancel (by positivity) (by simp),one_mul]

theorem project [DecidableEq I] (n : I → ℕ) (hn : ∀ i, 0<n i) (i : I) (μ : Fin (n i) → Measure X) :
    mix (fun z : ∀ j, Fin (n j) => μ (z i)) = mix μ := by
  let : ∀ j, Nonempty (Fin (n j)) := fun j => ⟨⟨0,hn j⟩⟩
  let e := Equiv.piSplitAt i (fun j => Fin (n j))
  exact (UniformMixtures.reindex e (fun p => μ p.1)).trans (fst μ)

theorem fixed (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)] (ν : Measure Y)
    [IsFiniteMeasure ν] : (mix μ).prod ν = mix (fun i => (μ i).prod ν) := by
  have h := Lax641446.UniformMixtures.prod μ (fun _ : Unit => ν)
  rw [UniformMixtures.const] at h
  exact h.trans (fst (fun i => (μ i).prod ν))

theorem atomic [Fintype X] [MeasurableSingletonClass X] {d : ℕ}
    (hd : 0<d) (x : Fin d → X) :
    (pmf (mapLaw (uniform _ ⟨⟨0,hd⟩⟩) x)).toMeasure = mix (fun i => Measure.dirac (x i)) := by
  let U := uniform (Fin d) ⟨⟨0,hd⟩⟩
  have e : (pmf U).toMeasure = mix (fun i : Fin d => Measure.dirac i) := by
    apply Measure.ext_of_singleton
    intro i
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),UniformMixtures.apply]
    simp [U,pmf,uniform,Set.indicator,one_div,ENNReal.ofReal_inv_of_pos
      (by exact_mod_cast hd : (0:ℝ)<d)]
  rw [←(PrimaryPresentations.pmf_map U x).map_eq,e,UniformMixtures.map _ (measurable_of_finite x)]
  simp only [Measure.map_dirac]

theorem exchange (μ : I → J → Measure X) (w : J → ℝ≥0∞) :
    (∑ j, w j • mix (fun i => μ i j)) = mix (fun i => ∑ j, w j • μ i j) := by
  ext s _
  simp only [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,UniformMixtures.apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ac_rfl

variable {b k : ℕ} {M : Tests b}

def tagged (J : ℕ) (α : ℝ) (h0 : 0≤α) (h1 : α≤1) (u : Mode M → Program b k × Program b k) :=
  ∑ c : Option (Tag M J), ENNReal.ofReal ((labels M J α h0 h1).weight c) •
    (fixedFresh (u (chosen c))).map (fun y => (c,y))

instance freshProb (u : Program b k × Program b k) : IsProbabilityMeasure (fixedFresh u) := by
  unfold fixedFresh
  infer_instance

instance tagProb (J : ℕ) (α : ℝ) (h0 : 0≤α) (h1 : α≤1)
    (u : Mode M → Program b k × Program b k) : IsProbabilityMeasure (tagged J α h0 h1 u) := by
  constructor
  rw [tagged,Measure.finsetSum_apply]
  have mass (c : Option (Tag M J)) :
      ((fixedFresh (u (chosen c))).map (fun y => (c,y))) Set.univ=1 := by
    have mk : Measurable (fun y : Fresh b k => (c,y)) := measurable_const.prodMk measurable_id
    rw [Measure.map_apply mk MeasurableSet.univ]
    simp
  simp only [Measure.smul_apply,smul_eq_mul,mass,mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun d _ => (labels M J α h0 h1).nonnegative d),
    (labels M J α h0 h1).total,ENNReal.ofReal_one]

instance probability (J : ℕ) (α : ℝ) (h0 : 0≤α) (h1 : α≤1)
    (x : Program b k) (u : Mode M → Program b k × Program b k) :
    IsProbabilityMeasure (conditional J α h0 h1 x u) :=
  inferInstanceAs (IsProbabilityMeasure (((Measure.dirac x).prod amplitude).prod (tagged J α h0 h1 u)))

/--
---
conclusion: Lax641446.ConditionalSlot.sample
---
Expand each finite program law as a uniform average of point masses.
For each tag only its chosen fresh input matters, so averaging over
all other menu coordinates preserves this law. Interchange the tag
sum with this average and take the independent product with the
primary program and its amplitude.
-/
theorem sample (P : Sampler M k) (J : ℕ) (α : ℝ) (h0 : 0≤α) (h1 : α≤1)
    {I : Type} [Fintype I] (d : ℕ) (n : I → ℕ) (hd : 0<d) (hn : ∀ i, 0<n i)
    (ix : Mode M → I) (x : Fin d → Program b k)
    (u : ∀ i, Fin (n i) → Program b k × Program b k)
    (primary : mapLaw (uniform _ ⟨⟨0,hd⟩⟩) x=P.primary)
    (fresh : ∀ m, mapLaw (uniform _ ⟨⟨0,hn (ix m)⟩⟩) (u (ix m))=P.fresh m) :
    sampleLaw P J α h0 h1 =
      mix (fun z : Fin d × (∀ i, Fin (n i)) =>
        conditional J α h0 h1 (x z.1) (fun m => u (ix m) (z.2 (ix m)))) := by
  let v := fun (z : ∀ i, Fin (n i)) (m : Mode M) => u (ix m) (z (ix m))
  have fl (m : Mode M) : freshLaw P m = mix (fun z => fixedFresh (v z m)) := by
    rw [freshLaw,←fresh m,atomic (hn (ix m)),fixed]
    exact (project n hn (ix m) (fun i => fixedFresh (u (ix m) i))).symm
  have tl : trialLaw P J α h0 h1 = mix (fun z => tagged J α h0 h1 (v z)) := by
    unfold trialLaw tagged
    rw [←exchange (fun z (c : Option (Tag M J)) =>
      (fixedFresh (v z (chosen c))).map (fun y => (c,y))) (fun c => ENNReal.ofReal ((labels M J α h0 h1).weight c))]
    apply Finset.sum_congr rfl
    intro c _
    rw [fl,UniformMixtures.map _ (f:=fun y : Fresh b k => (c,y)) (measurable_const.prodMk measurable_id)]
  rw [sampleLaw,tl,←primary,atomic hd,fixed,Lax641446.UniformMixtures.prod]
  rfl

end
end Lax641446Proofs.ConditionalSlot
