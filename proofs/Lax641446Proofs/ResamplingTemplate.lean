import Lax641446.ResamplingTemplate
import Lax641446Proofs.ComparisonTemplates
import Lax641446Proofs.ScoreResampling

namespace Lax641446Proofs.ResamplingTemplate
open MeasureTheory Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.RoundedScores Lax641446.DemandTemplate
open Lax641446.ComparisonTemplates Lax641446.PrimaryScoreLaw Lax641446.FiniteWeights Lax641446.ResamplingTemplate
open scoped Classical ENNReal
noncomputable section

private theorem pack_m (n : ℕ) : Measurable (pack (n:=n)) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [pack,Fin.append_left]
    exact measurable_fst.comp (measurable_pi_apply i)
  · simp only [pack,Fin.append_right]
    exact measurable_snd.comp (measurable_pi_apply i)

private theorem unpack {b k h d q : ℕ} (C : Coding b q) (ss : List ℝ) (hh : 0<h) (hd : 0<d)
    (draw : Fin d → Program b k) (fit : ss.length*k≤C.arity) (W : ℕ)
    (i : Fin (Fintype.card (Draw h d ss.length))) (side : Bool) (v : Fin ss.length → ℝ × ℝ) :
    (scheme C ss hh hd draw fit W).score side i (pack v) =
      endpoint ss draw ((Fintype.equivFin (Draw h d ss.length)).symm i) side v := by
  let s := (Fintype.equivFin (Draw h d ss.length)).symm i
  let p : Lax641446.ResamplingTemplate.Pattern k ss.length := (keep s,fun side j => (draw (chosen s side j)).test)
  let read (p : Lax641446.ResamplingTemplate.Pattern k ss.length) (w : Assignment b) :=
    numerical ss fit (p.2 side) (amplitudes p.1 side (pack v)) (restrictBits (names draw (chosen s side)) w)
  rw [endpoint,Lax641446Proofs.DemandTemplate.reads C ss draw fit]
  change read ((Fintype.equivFin (Lax641446.ResamplingTemplate.Pattern k ss.length)).symm (Fintype.equivFin _ p)) = read p
  exact congrArg read ((Fintype.equivFin _).symm_apply_apply p)

/--
---
conclusion: Lax641446.ResamplingTemplate.realized
---
Decode the seed as its tuple of independent public flags and programs.
The numerical vector contains both independently drawn amplitudes in
each slot. Restricting the rounded-table construction to either side
recovers exactly its selected programs and amplitudes before applying the lookup.
-/
theorem realized {b k h d q : ℕ} (C : Coding b q) (ss : List ℝ) (hh : 0<h) (hd : 0<d)
    (draw : Fin d → Program b k) (fit : ss.length*k≤C.arity) (W : ℕ) (G : Score b → Score b → ℝ)
    (mg : Measurable (Function.uncurry G)) :
    (scheme C ss hh hd draw fit W).raw G =
      W*∑ s : Draw h d ss.length, (1/(Fintype.card (Draw h d ss.length):ℝ))*
        ∫ v, G (endpoint ss draw s false v) (endpoint ss draw s true v) ∂amplitudeLaw ss.length := by
  let U := scheme C ss hh hd draw fit W
  let e := (Fintype.equivFin (Draw h d ss.length)).symm
  let avg (s : Draw h d ss.length) := 1/(Fintype.card (Draw h d ss.length):ℝ)*
    ∫ v, G (endpoint ss draw s false v) (endpoint ss draw s true v) ∂amplitudeLaw ss.length
  change U.raw G = W*∑ s, avg s
  have score_m (side) (s : Fin U.seeds) : Measurable (U.score side s) := measurable_pi_lambda _ fun _ => U.measurable _ _ _
  have one (s : Fin U.seeds) : (U.weight s:ℝ)*
      (∫ v, G (U.score false s v) (U.score true s v) ∂U.law (U.pattern s)) = W*avg (e s) := by
    have obs : Measurable (fun v => G (U.score false s v) (U.score true s v)) :=
      mg.comp ((score_m false s).prodMk (score_m true s))
    change ((1/(Fintype.card (Draw h d ss.length):ℚ):ℚ):ℝ)*(∫ v, G (U.score false s v) (U.score true s v) ∂(W:ℝ≥0∞) • (amplitudeLaw ss.length).map pack) = _
    rw [integral_smul_measure,integral_map (pack_m _).aemeasurable obs.aestronglyMeasurable]
    have r (side) (v) := unpack C ss hh hd draw fit W s side v
    change _*((W:ℝ≥0∞).toReal • ∫ y, G ((scheme C ss hh hd draw fit W).score false s (pack y)) ((scheme C ss hh hd draw fit W).score true s (pack y)) ∂_) = _
    simp only [r,ENNReal.toReal_natCast,smul_eq_mul,avg,e,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
    ring
  calc
    U.raw G = ∑ s : Fin U.seeds, W*avg (e s) := Finset.sum_congr rfl fun s _ => one s
    _ = _ := (e.sum_comp (fun s => W*avg s)).trans (Finset.mul_sum ..).symm

/--
---
conclusion: Lax641446.ResamplingTemplate.support
---
Both independent amplitudes in every slot have absolute value at most
one almost surely. Every mask therefore preserves the demand radius.
The normalized program draws and amplitude law leave exactly the specified
external comparison weight.
-/
theorem support {b k h d q : ℕ} (C : Coding b q) (ss : List ℝ) (hh : 0<h) (hd : 0<d)
    (draw : Fin d → Program b k) (fit : ss.length*k≤C.arity) (room : radius ss≤C.radius) (W : ℕ) :
    (scheme C ss hh hd draw fit W).bounded C.radius ∧ (scheme C ss hh hd draw fit W).raw (fun _ _ => 1)=W := by
  let U := scheme C ss hh hd draw fit W
  have prob : IsProbabilityMeasure (amplitudeLaw ss.length) := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin ss.length => amplitude.prod amplitude)))
  constructor
  · intro i
    apply Measure.ae_smul_measure
    have ms (side) (w : Assignment b) : Measurable (fun v => U.score side i v w) := U.measurable _ _ _
    have event : MeasurableSet {v | ∀ side w, |U.score side i v w|≤C.radius} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun side => MeasurableSet.iInter fun w => measurableSet_le (continuous_abs.measurable.comp (ms side w)) measurable_const
    apply (ae_map_iff (pack_m _).aemeasurable event).2
    have axes (u : Fin ss.length) : ∀ᵐ v ∂amplitudeLaw ss.length, |(v u).1|≤1 ∧ |(v u).2|≤1 := by
      have p := measurePreserving_eval (fun _ : Fin ss.length => amplitude.prod amplitude) u
      exact p.quasiMeasurePreserving.ae ((Measure.quasiMeasurePreserving_fst.ae Lax641446Proofs.PrimaryScoreLaw.amplitude_support).and
        (Measure.quasiMeasurePreserving_snd.ae Lax641446Proofs.PrimaryScoreLaw.amplitude_support))
    filter_upwards [ae_all_iff.mpr axes] with v hv
    intro side w
    rw [unpack C ss hh hd draw fit W i side v]
    unfold endpoint Lax641446.DemandTemplate.score Lax641446.PrimaryScoreCoordinates.addSlots
    simp only [Pi.zero_apply,zero_add]
    calc
      _ ≤ ∑ u, |ss.get u*amplitudes (keep _) side (pack v) u*indicator ((draw (chosen _ side u)).eval w)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ u, |ss.get u| := by
        apply Finset.sum_le_sum
        intro u _
        have val (m : Fin ss.length → Bool) : |amplitudes m side (pack v) u|≤1 := by
          unfold amplitudes; split
          · simpa only [pack,Fin.append_right] using (hv u).2
          · simpa only [pack,Fin.append_left] using (hv u).1
        cases (draw (chosen _ side u)).eval w <;> simp [indicator,abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (val _)
      _ = radius ss := by rw [←Fin.sum_ofFn]; exact congrArg List.sum (List.ofFn_getElem_eq_map ss abs)
      _ ≤ _ := room
  · rw [realized C ss hh hd draw fit W _ measurable_const]
    have nh : (h:ℝ)≠0 := by positivity
    have nd : (d:ℝ)≠0 := by positivity
    simp [Draw,Atom,nh,nd]

end
end Lax641446Proofs.ResamplingTemplate
