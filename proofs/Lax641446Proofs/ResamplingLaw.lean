import Lax641446.ResamplingLaw
import Lax641446Proofs.ResamplingTemplate
import Mathlib.MeasureTheory.Integral.Pi

namespace Lax641446Proofs.ResamplingLaw
open MeasureTheory ProbabilityTheory Set Lax641446.ResamplingTemplate Lax641446.ResamplingLaw Lax641446.ScoreCells
open Lax641446.DemandTemplate Lax641446.ScoreResampling Lax641446.ExteriorSelection Lax641446.PrimaryScoreLaw
open Lax641446.EntropyRounding
open scoped ENNReal Classical
noncomputable section

section
variable {ι : Type} [Fintype ι] {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/--
---
conclusion: Lax641446.ResamplingLaw.product
---
A rectangular event in the paired coordinates has independent slices
after conditioning on the first vector. Integrate the product of their
probabilities. Independence of the first coordinates factors it into
the product of the one-slot probabilities.
-/
theorem product (μ : ι → Measure X) (ν : ι → Measure Y) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving pairCoordinates ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi fun i => (μ i).prod (ν i)) := by
  classical
  have mz : Measurable (pairCoordinates (ι:=ι) (X:=X) (Y:=Y)) := measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨mz,(Measure.pi_eq (fun E mE => ?_)).symm⟩
  let f (i : ι) (x : X) := ν i (Prod.mk x ⁻¹' E i)
  have mf (i) : Measurable (f i) := measurable_measure_prodMk_left (mE i)
  let B := pairCoordinates (ι:=ι) (X:=X) (Y:=Y) ⁻¹' univ.pi E
  have mb : MeasurableSet B := (MeasurableSet.univ_pi mE).preimage mz
  have slice (x : ι → X) : Prod.mk x ⁻¹' B = univ.pi (fun i => Prod.mk (x i) ⁻¹' E i) := by
    ext y
    simp [B,pairCoordinates]
  rw [Measure.map_apply mz (MeasurableSet.univ_pi mE),Measure.prod_apply mb]
  change (∫⁻ x, Measure.pi ν (Prod.mk x ⁻¹' B) ∂Measure.pi μ) = _
  simp only [slice,Measure.pi_pi]
  have indep := iIndepFun_pi (μ:=μ) (X:=f) (fun i => (mf i).aemeasurable)
  rw [show (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i (x i) ∂Measure.pi μ from
    lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ indep (fun i => (mf i).comp (measurable_pi_apply i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [Measure.prod_apply (mE i)]
  exact ((measurePreserving_eval μ i).map_eq ▸ lintegral_map (mf i) (measurable_pi_apply i)).symm

end

private theorem uniform_single {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] [Nonempty X] (x : X) :
    uniform X {x} = ENNReal.ofReal (1/(Fintype.card X:ℝ)) := by
  rw [uniform,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
  rfl

private theorem uniform_prod (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y] :
    uniform (X × Y) = (uniform X).prod (uniform Y) := by
  have : IsProbabilityMeasure (uniform Y) := inferInstanceAs (IsProbabilityMeasure (pmf _).toMeasure)
  apply Measure.ext_of_singleton
  rintro ⟨x,y⟩
  rw [uniform_single,←singleton_prod_singleton,Measure.prod_prod,uniform_single,uniform_single,Fintype.card_prod,Nat.cast_mul,←ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private theorem cross {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun z : (X × X) × Y × Y => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((μ.prod μ).prod (ν.prod ν)) ((μ.prod ν).prod (μ.prod ν)) := by
  have swap := (Measure.measurePreserving_swap (μ:=μ) (ν:=ν)).prod (MeasurePreserving.id ν)
  have inner := (measurePreserving_prodAssoc ν μ ν).comp (swap.comp (measurePreserving_prodAssoc μ ν ν).symm)
  exact (measurePreserving_prodAssoc μ ν (μ.prod ν)).symm.comp (((MeasurePreserving.id μ).prod inner).comp (measurePreserving_prodAssoc μ μ (ν.prod ν)))

theorem select_pair {I Y : Type} [MeasurableSpace I] [MeasurableSingletonClass I] [DecidableEq I] [MeasurableSpace Y]
    (P : Measure I) [IsProbabilityMeasure P] (ν : Measure Y) [IsProbabilityMeasure ν] (z₀ : I) (ρ : ℝ) (hn : 0≤ρ)
    (prob : P {z₀}=ENNReal.ofReal ρ) :
    MeasurePreserving (fun z : I × Y × Y => (z.2.1,if z.1=z₀ then z.2.2 else z.2.1))
      (P.prod (ν.prod ν)) (refresh ν ρ) := by
  let f (z : I × Y × Y) := (z.2.1,if z.1=z₀ then z.2.2 else z.2.1)
  have mf : Measurable f := (measurable_fst.comp measurable_snd).prodMk
    (Measurable.ite ((measurableSet_singleton z₀).preimage measurable_fst) (measurable_snd.comp measurable_snd) (measurable_fst.comp measurable_snd))
  refine ⟨mf,?_⟩
  ext E mE
  let d := (ν.map (fun x => (x,x))) E
  let r := (ν.prod ν) E
  change (P.prod (ν.prod ν)).map f E = _
  rw [Measure.map_apply mf mE,Measure.prod_apply (mf mE)]
  have section' (i : I) : (ν.prod ν) (Prod.mk i ⁻¹' (f ⁻¹' E)) = if i=z₀ then r else d := by
    by_cases zero : i=z₀
    · subst i; rw [if_pos rfl]
      apply congrArg (ν.prod ν)
      ext ⟨y,z⟩
      simp [f]
    · simp only [if_neg zero]
      let diag (x : Y) := (x,x)
      have dm : Measurable diag := measurable_id.prodMk measurable_id
      change _ = ν.map diag E
      rw [Measure.map_apply dm mE]
      have sets : Prod.mk i ⁻¹' (f ⁻¹' E) = (diag ⁻¹' E) ×ˢ univ := by ext z; simp [f,zero,diag]
      rw [sets,Measure.prod_prod,measure_univ,mul_one]
  simp_rw [section']
  let D : Set I := {z₀}
  have sep : (fun i : I => if i=z₀ then r else d) = D.piecewise (fun _ => r) (fun _ => d) := rfl
  rw [sep,lintegral_piecewise (measurableSet_singleton z₀),setLIntegral_const,setLIntegral_const]
  have rd : P D = ENNReal.ofReal ρ := prob
  have rc : P Dᶜ = ENNReal.ofReal (1-ρ) := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton z₀),rd,ENNReal.ofReal_sub 1 hn,ENNReal.ofReal_one]
  rw [rd,rc,refresh,Measure.add_apply,Measure.smul_apply,Measure.smul_apply]
  change r*ENNReal.ofReal ρ+d*ENNReal.ofReal (1-ρ) = ENNReal.ofReal (1-ρ)*d+ENNReal.ofReal ρ*r
  ac_rfl

private theorem flag {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] (h : ℕ) (hh : 0<h) :
    let _ : Nonempty (Fin h) := ⟨⟨0,hh⟩⟩
    MeasurePreserving (fun z : Fin h × Y × Y => (z.2.1,if z.1.val=0 then z.2.2 else z.2.1))
      ((uniform (Fin h)).prod (ν.prod ν)) (refresh ν (1/h)) := by
  let _ : Nonempty (Fin h) := ⟨⟨0,hh⟩⟩
  let z₀ : Fin h := ⟨0,hh⟩
  have : IsProbabilityMeasure (uniform (Fin h)) := inferInstanceAs (IsProbabilityMeasure (pmf _).toMeasure)
  have e (i : Fin h) : (i=z₀) ↔ i.val=0 := Fin.ext_iff
  simpa only [e] using select_pair (uniform (Fin h)) ν z₀ (1/h) (by positivity) (by simpa using uniform_single z₀)

/--
---
conclusion: Lax641446.ResamplingLaw.refresh_slot
---
Separate the uniform flag and both program draws. Pair each program
with its own independent amplitude and push its evaluation to the
actual primary law. The flag selects the independent pair with
probability the reciprocal of its range and the diagonal otherwise.
-/
theorem refresh_slot {b k h d : ℕ} (hh : 0<h) (hd : 0<d) (draw : Fin d → Program b k) :
    let _ : Nonempty (Fin h) := ⟨⟨0,hh⟩⟩
    let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    let μ := (pmf (predicateLaw hd draw)).toMeasure.prod amplitude
    MeasurePreserving (slot (h:=h) draw) ((uniform (Atom h d)).prod (amplitude.prod amplitude)) (refresh μ (1/h)) := by
  let _ : Nonempty (Fin h) := ⟨⟨0,hh⟩⟩
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let U := uniform (Fin d)
  let F := uniform (Fin h)
  let μ := (pmf (predicateLaw hd draw)).toMeasure.prod amplitude
  have : IsProbabilityMeasure U := inferInstanceAs (IsProbabilityMeasure (pmf _).toMeasure)
  have samp : MeasurePreserving (fun i => (draw i).eval) U (pmf (predicateLaw hd draw)).toMeasure :=
    Lax641446Proofs.PrimaryPresentations.pmf_map _ _
  have both := samp.prod (MeasurePreserving.id amplitude)
  have paths := (both.prod both).comp (cross U amplitude)
  have join := ((MeasurePreserving.id F).prod paths).comp (measurePreserving_prodAssoc F (U.prod U) (amplitude.prod amplitude))
  change MeasurePreserving _ ((uniform (Fin h × Fin d × Fin d)).prod _) _
  rw [uniform_prod (Fin h) (Fin d × Fin d),uniform_prod (Fin d) (Fin d)]
  exact (flag μ h hh).comp join

private theorem uniform_pi {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] [Nonempty X] (n : ℕ) :
    uniform (Fin n → X) = Measure.pi (fun _ : Fin n => uniform X) := by
  have : IsProbabilityMeasure (uniform X) := inferInstanceAs (IsProbabilityMeasure (pmf _).toMeasure)
  apply Measure.ext_of_singleton
  intro x
  rw [uniform_single,Measure.pi_singleton]
  simp only [uniform_single,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Fintype.card_fun,Nat.cast_pow]
  rw [←ENNReal.ofReal_pow (by positivity)]
  congr 1; simp

private theorem pairScore_m {b : ℕ} (ss : List ℝ) (side : Bool) : Measurable (pairScore (b:=b) ss side) := by
  apply measurable_pi_lambda
  intro w
  apply Finset.measurable_fun_sum
  intro i _
  have one : Measurable (atTruth (b:=b) w (ss.get i)) :=
    (measurable_const.mul ((measurable_of_finite Lax641446.FiniteWeights.indicator).comp ((measurable_pi_apply w).comp measurable_fst))).mul measurable_snd
  cases side
  · exact one.comp (measurable_fst.comp (measurable_pi_apply i))
  · exact one.comp (measurable_snd.comp (measurable_pi_apply i))

private theorem read {b k h d : ℕ} (ss : List ℝ) (draw : Fin d → Program b k) (s : Draw h d ss.length)
    (v : Fin ss.length → ℝ × ℝ) (side : Bool) :
    endpoint ss draw s side v = pairScore ss side (fun i => slot draw (s i,v i)) := by
  funext w
  simp only [endpoint,Lax641446.DemandTemplate.score,Lax641446.PrimaryScoreCoordinates.addSlots,Pi.zero_apply,zero_add,pairScore]
  apply Finset.sum_congr rfl
  intro i _
  have right : pack v (Fin.natAdd ss.length i)=(v i).2 := Fin.append_right ..
  have left : pack v (i.castAdd ss.length)=(v i).1 := Fin.append_left ..
  cases side <;> by_cases hr : (s i).1.val=0 <;>
    simp [atTruth,keep,chosen,amplitudes,Lax641446.ResamplingLaw.slot,hr,right,left,-Fin.natAdd_eq_addNat] <;> ring

/--
---
conclusion: Lax641446.ResamplingLaw.comparison
---
Pair the finite draws and amplitude vectors coordinatewise, then apply
the one-slot refresh law to every independent coordinate. Fubini's
theorem turns the integral into exactly the uniform seed sum defining
the realized comparison.
-/
theorem comparison {b k h d q : ℕ} (C : Lax641446.ScoreKeys.Coding b q) (ss : List ℝ) (hh : 0<h) (hd : 0<d)
    (draw : Fin d → Program b k) (fit : ss.length*k≤C.arity) (W : ℕ)
    (G : Lax641446.RoundedScores.Score b → Lax641446.RoundedScores.Score b → ℝ) (mg : Measurable (Function.uncurry G)) :
    let μ := (pmf (predicateLaw hd draw)).toMeasure.prod amplitude
    let ν := Measure.pi (fun _ : Fin ss.length => refresh μ (1/h))
    let cost := fun z => G (pairScore ss false z) (pairScore ss true z)
    Integrable cost ν → (scheme C ss hh hd draw fit W).raw G = W*∫ z, cost z ∂ν := by
  let _ : Nonempty (Fin h) := ⟨⟨0,hh⟩⟩
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let A := Atom h d
  let n := ss.length
  let μ := (pmf (predicateLaw hd draw)).toMeasure.prod amplitude
  let ν := Measure.pi (fun _ : Fin n => refresh μ (1/h))
  let cost := fun z => G (pairScore ss false z) (pairScore ss true z)
  let data (z : Draw h d ss.length × (Fin ss.length → ℝ × ℝ)) (i : Fin ss.length) := slot draw (z.1 i,z.2 i)
  have : IsProbabilityMeasure (uniform A) := inferInstanceAs (IsProbabilityMeasure (pmf _).toMeasure)
  have : IsProbabilityMeasure (amplitudeLaw ss.length) := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin ss.length => amplitude.prod amplitude)))
  have first := Lax641446.ResamplingLaw.product (ι:=Fin n) (fun _ => uniform A) (fun _ => amplitude.prod amplitude)
  have pr : IsProbabilityMeasure (refresh μ (1/h)) := (Lax641446.ScoreResampling.marginals μ _ (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hh))).1
  have second := measurePreserving_pi (fun _ : Fin n => (uniform A).prod (amplitude.prod amplitude)) (fun _ => refresh μ (1/h))
    (fun _ => Lax641446.ResamplingLaw.refresh_slot hh hd draw)
  have joint : MeasurePreserving data ((uniform (Draw h d n)).prod (amplitudeLaw n)) ν := by
    rw [uniform_pi]; exact second.comp first
  have mc : Measurable cost := mg.comp ((pairScore_m ss false).prodMk (pairScore_m ss true))
  change Integrable cost ν → _
  intro integ
  have it : Integrable (fun z => cost (data z)) ((uniform (Draw h d n)).prod (amplitudeLaw n)) :=
    joint.integrable_comp_of_integrable integ
  have eq := (integral_map (μ:=((uniform (Draw h d n)).prod (amplitudeLaw n))) joint.measurable.aemeasurable mc.aestronglyMeasurable)
  rw [joint.map_eq] at eq
  rw [Lax641446.ResamplingTemplate.realized C ss hh hd draw fit W G mg]
  apply congrArg ((W:ℝ) * ·)
  change _ = ∫ z, cost z ∂ν
  rw [eq,integral_prod _ it]
  rw [uniform,Lax641446Proofs.PrimaryScoreLaw.pmf_average]
  unfold mean
  apply Finset.sum_congr rfl
  intro s _
  apply congrArg ((1/(Fintype.card (Draw h d ss.length):ℝ)) * ·)
  apply integral_congr_ae
  filter_upwards with v
  exact congrArg₂ G (read ss draw s v false) (read ss draw s v true)

/--
---
conclusion: Lax641446.ResamplingLaw.witness
---
At the witness the two scores differ by the sum of the actual refreshed
slot differences. The checked resampling second-moment bound applies
with the finite flag range and the weight used in this template.
-/
theorem witness {b k d q : ℕ} (C : Lax641446.ScoreKeys.Coding b q) (T : ℕ) (hT : 0<T)
    (hd : 0<d) (draw : Fin d → Program b k) (w : Lax641446.RoundedScores.Assignment b)
    (stages : List Lax641446.DemandSlots.Stage)
    (ok : Lax641446.DemandSlots.Admissible (mean (predicateLaw hd draw) (fun r => Lax641446.FiniteWeights.indicator (r w))) stages)
    (fit : (Lax641446.DemandSlots.scales stages).length*k≤C.arity) :
    let ss := Lax641446.DemandSlots.scales stages
    let U := scheme C ss (show 0<2048*T^2 by positivity) hd draw fit (16*T)
    U.raw (fun X Y => |X w-Y w|) < 1 := by
  let ss := Lax641446.DemandSlots.scales stages
  let f (i : Fin ss.length) := atTruth w (ss.get i)
  have diff (v) : pairScore ss false v w-pairScore ss true v w = difference f v := by
    simp only [pairScore,Bool.false_eq_true,if_false,if_true,←Finset.sum_sub_distrib,difference,f]
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hp : 0<2048*T^2 := by positivity
  have rh : 1/(2048*(T:ℝ)^2)≤1 := (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg ((T:ℝ)-1)])
  have it := Lax641446Proofs.ScoreResampling.truth_integrable (predicateLaw hd draw) w ss _ (by positivity : 0≤1/(2048*(T:ℝ)^2)) rh
  have cost := Lax641446.ScoreResampling.truth (predicateLaw hd draw) w stages ok (T:ℝ) ht
  have mg : Measurable (Function.uncurry (fun X Y : Lax641446.RoundedScores.Score b => |X w-Y w|)) :=
    continuous_abs.measurable.comp (((measurable_pi_apply w).comp measurable_fst).sub ((measurable_pi_apply w).comp measurable_snd))
  have compiled := Lax641446.ResamplingLaw.comparison C ss hp hd draw fit (16*T) _ mg
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,diff] at compiled
  exact (compiled it).trans_lt (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using cost)

open Lax641446.FormulaDemand Lax641446.FormulaSchedule Lax641446.FundedHistory Lax641446.ScoreTestParameters
/--
---
conclusion: Lax641446.ResamplingLaw.calibrated
---
The formula's uniform primary program decodes to its repeated conjunction
law. At any perfect assignment the hit rate is the one funding the
schedule. Apply the witness estimate and exact mass calculation to that
same formula and grid.
-/
theorem calibrated {q : ℕ} (hq : 0<q) (A : Calibration q) (H : Plan (A.funding hq) A.common.queries)
    {mix : ℝ} {F : Lax641446.GapReduction.Formula} (E : Presentation A.common mix (lower q) (upper q) (clip q) F)
    (G : Grid E.bits A.common.queries (scales H)) :
    let U := formula hq A H E G
    U.bounded G.coding.radius ∧ U.raw (fun _ _ => 1)=16*Lax641446.FormulaSchedule.T q ∧
      ∀ w, Lax641446.PrimitiveFamily.Perfect E.D w → U.raw (fun X Y => |X w-Y w|)<1 := by
  have pos : 0<2048*(100*q)^2 := by positivity
  have mass := Lax641446.ResamplingTemplate.support G.coding (scales H) pos E.publicSeeds.positive E.publicSeeds.primary G.fit G.room (16*(100*q))
  refine ⟨mass.1,by simpa only [formula,Nat.cast_mul,Nat.cast_ofNat,Lax641446.FormulaSchedule.T] using mass.2,?_⟩
  intro w honest
  have hit : mean (predicateLaw E.publicSeeds.positive E.publicSeeds.primary) (fun r => Lax641446.FiniteWeights.indicator (r w))=A.common.hit := by
    rw [Lax641446Proofs.FormulaDemand.predicate E,Lax641446Proofs.TruthSlots.truth_rate _ _ _ honest]
    rw [←E.hit_eq,Lax641446.ExteriorSelection.Tests.p,E.source,E.length_eq]
  apply Lax641446.ResamplingLaw.witness G.coding (100*q) (by positivity) E.publicSeeds.positive E.publicSeeds.primary w (Lax641446.FrozenScoreExperiment.stages H.history) _ G.fit
  rw [hit]
  exact (Lax641446.FundedHistory.stages H).2.1

end
end Lax641446Proofs.ResamplingLaw
