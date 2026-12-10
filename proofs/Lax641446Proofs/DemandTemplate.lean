import Lax641446.DemandTemplate
import Lax641446Proofs.PrimaryScoreCoordinates
import Lax641446Proofs.PrimitivePrograms
import Lax641446Proofs.ScoreKeys
import Lax641446Proofs.NumericalExperiments

namespace Lax641446Proofs.DemandTemplate
open MeasureTheory Filter Lax641446.NumericalExperiments Lax641446.ScoreKeys Lax641446.ScoreCells
open Lax641446.FiniteWeights Lax641446.PrimaryScoreCoordinates Lax641446.PrimaryScoreLaw
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.PrefixLaws Lax641446.EntropyRounding
open Lax641446.DemandTemplate Lax641446.ScoreErasureProduct
open scoped Classical
noncomputable section

private theorem reads {b k d q : ℕ} (C : Coding b q) (ss : List ℝ) (draw : Fin d → Program b k)
    (fit : ss.length*k≤C.arity) (s : Seeds d ss.length) (v : Fin ss.length → ℝ) :
    Lax641446.DemandTemplate.score ss draw s v = fun w =>
      numerical ss fit (fun i => (draw (s i)).test) v (restrictBits (names draw s) w) := by
  funext w
  simp only [Lax641446.DemandTemplate.score,addSlots,Pi.zero_apply,zero_add,numerical]
  apply Finset.sum_congr rfl
  intro j _
  congr 3
  unfold Program.eval
  congr 1
  funext i
  let z : Fin (ss.length*k) := finProdFinEquiv (j,i)
  have eq : names draw s (z.castLE fit)=(draw (s j)).names i := by
    unfold names
    have h : (z.castLE fit).val<ss.length*k := z.isLt
    rw [dif_pos h]
    change (draw (s (finProdFinEquiv.symm z).1)).names (finProdFinEquiv.symm z).2=_
    simp only [z,Equiv.symm_apply_apply]
  change _ = ((names draw s (z.castLE fit)).map w).getD false
  rw [eq]
  rfl

private theorem bounded_score {b k d : ℕ} (ss : List ℝ) (draw : Fin d → Program b k) (s : Seeds d ss.length) :
    ∀ᵐ v ∂Measure.pi (fun _ : Fin ss.length => amplitude), ∀ w, |Lax641446.DemandTemplate.score ss draw s v w|≤radius ss := by
  have seen (i : Fin ss.length) : ∀ᵐ v ∂Measure.pi (fun _ : Fin ss.length => amplitude), |v i|≤1 :=
    (measurePreserving_eval (fun _ : Fin ss.length => amplitude) i).quasiMeasurePreserving.ae Lax641446Proofs.PrimaryScoreLaw.amplitude_support
  filter_upwards [ae_all_iff.mpr seen] with v hv
  intro w
  simp only [Lax641446.DemandTemplate.score,addSlots,Pi.zero_apply,zero_add]
  calc
    _ ≤ ∑ j, |ss.get j*v j*indicator ((draw (s j)).eval w)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j, |ss.get j| := by
      apply Finset.sum_le_sum
      intro j _
      cases h : (draw (s j)).eval w <;> simp [indicator,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hv j)
    _ = _ := by
      rw [←Fin.sum_ofFn]
      exact congrArg List.sum (List.ofFn_getElem_eq_map ss abs)

/--
---
conclusion: Lax641446.DemandTemplate.key
---
Read the truth table row indexed by the assignment's padded bit names.
Each block of the row reproduces the original program evaluation, so
rounding the local amplitude table gives exactly the key of the score.
-/
theorem key {b k d q : ℕ} (C : Coding b q) (ss : List ℝ) (hd : 0<d) (draw : Fin d → Program b k)
    (fit : ss.length*k≤C.arity) (s : Fin (Fintype.card (Seeds d ss.length))) (v : Fin ss.length → ℝ) :
    C.round (Lax641446.DemandTemplate.score ss draw (decodeSeed d ss.length s) v) = (template C ss hd draw fit).result s v := by
  rw [reads C ss draw fit]
  apply congrArg C.number
  apply Subtype.ext
  funext w
  rw [Lax641446Proofs.ScoreKeys.round_local]
  simp [template,evaluate]

/--
---
conclusion: Lax641446.DemandTemplate.local_score
---
The names and the local truth table give one description for every
amplitude vector. Each coordinate of the vector has absolute value at
most one almost surely, so the sum of absolute scales bounds the score.
-/
theorem local_score {b k d q : ℕ} (C : Coding b q) (ss : List ℝ) (draw : Fin d → Program b k)
    (fit : ss.length*k≤C.arity) (room : radius ss≤C.radius) (s : Seeds d ss.length) :
    Measurable (Lax641446.DemandTemplate.score ss draw s) ∧ ∀ᵐ v ∂Measure.pi (fun _ : Fin ss.length => amplitude),
      C.Local (Lax641446.DemandTemplate.score ss draw s v) := by
  constructor
  · apply measurable_pi_lambda
    intro w
    simp only [reads C ss draw fit]
    exact numerical_m ss fit _ _
  · filter_upwards [bounded_score ss draw s] with v hv
    exact ⟨⟨_,_,reads C ss draw fit s v⟩,fun w => (hv w).trans room⟩

/--
---
conclusion: Lax641446.DemandTemplate.counts
---
The seed is the tuple of independent public draws. Patterns retain only
the tuple of Boolean tables, and a local outcome retains one grid value
per formal answer row. The numerical law for each pattern has mass one.
-/
theorem counts {b k d q : ℕ} (C : Coding b q) (ss : List ℝ) (hd : 0<d) (draw : Fin d → Program b k)
    (fit : ss.length*k≤C.arity) :
    let X := template C ss hd draw fit
    X.seeds=d^ss.length ∧ X.patterns=(2^(2^k))^ss.length ∧ X.slots=(2*C.radius*C.mesh+1)^(2^C.arity) ∧
      0<X.seeds ∧ (∀ s, X.seed s=1/(d^(ss.length):ℕ)) ∧ total X.experiment.law=1 := by
  let X := template C ss hd draw fit
  have mass := Lax641446Proofs.NumericalExperiments.integrate X (fun _ => 1)
  have norm := congrArg (fun r : ℚ => (r:ℝ)) X.normalized
  push_cast at norm
  have prob (t) : IsProbabilityMeasure (X.law t) := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin ss.length => amplitude)))
  simp only [Template.average,integral_const,probReal_univ,one_smul,mul_one] at mass
  exact ⟨by simp [template,Seeds],by simp [template,Pattern,Cube],by simp [template,LocalTable,Cube],
    by simpa [template,Seeds] using pow_pos hd ss.length,by simp [template,Seeds],mass.symm.trans norm⟩

/--
---
conclusion: Lax641446.DemandTemplate.law
---
Reindex the seed sum as independent public programs and integrate the
amplitudes with the programs fixed. Pushing their evaluations through
the conjunction law yields the mixed primary-slot integral, which is
the demand law on whole score functions.
-/
theorem law {b k d q : ℕ} (C : Coding b q) (ss : List ℝ) (hd : 0<d) (draw : Fin d → Program b k)
    (fit : ss.length*k≤C.arity) (G : Score b → ℝ) (mG : Measurable G) (c : ℝ) (cap : ∀ B, |G B|≤c) :
    (template C ss hd draw fit).average (fun s v => G (Lax641446.DemandTemplate.score ss draw (decodeSeed d ss.length s) v)) =
      ∫ B, G B ∂demand (predicateLaw hd draw) ss := by
  let Q := Lax641446.FourCalibration.uniform (Fin d) ⟨⟨0,hd⟩⟩
  let read := fun i : Fin d => (draw i).eval
  have prod := Lax641446Proofs.PrimitivePrograms.products (fun _ : Fin ss.length => Q) read
  have mix := Lax641446Proofs.ScoreErasureProduct.law (predicateLaw hd draw) ss G mG c cap 0
  simp only [zero_add] at mix
  rw [←mix]
  change _ = mean (sampled (fun _ : Fin ss.length => mapLaw Q read)) (fun r => conditioned ss r G 0)
  rw [←prod,Lax641446Proofs.PrefixLaws.mean_map]
  let H (s : Seeds d ss.length) := ∫ v, G (Lax641446.DemandTemplate.score ss draw s v) ∂Measure.pi (fun _ => amplitude)
  let wt : ℝ := (1/(Fintype.card (Seeds d ss.length):ℚ):ℚ)
  change (∑ i, wt*H (decodeSeed d ss.length i)) = _
  rw [(decodeSeed d ss.length).sum_comp (fun s => wt*H s)]
  simp only [H,Lax641446.DemandTemplate.score,Lax641446Proofs.PrimaryScoreCoordinates.amplitudes ss _ G ⟨mG,c,cap⟩,mean,sampled]
  apply Finset.sum_congr rfl
  intro s _
  have mass : wt=∏ i : Fin ss.length, Q.weight (s i) := by
    simp [wt,Seeds,Q,Lax641446.FourCalibration.uniform]
  rw [mass]

/--
---
conclusion: Lax641446.DemandTemplate.evaluated
---
Clamp the witness value to the interval bounded by the sum of absolute
scales. Both the numerical template and the original demand law are
supported on that interval, so the clamped and original integrals agree
for every measurable locally bounded observable.
-/
theorem evaluated {b k d q : ℕ} (C : Coding b q) (ss : List ℝ) (hd : 0<d) (draw : Fin d → Program b k)
    (fit : ss.length*k≤C.arity) (w : Assignment b) (g : ℝ → ℝ) (mg : Measurable g)
    (bounded : Lax641446.DemandSlots.BoundedOnIntervals g) :
    (template C ss hd draw fit).average (fun s v => g (Lax641446.DemandTemplate.score ss draw (decodeSeed d ss.length s) v w)) =
      Lax641446.TruthSlots.stack (predicateLaw hd draw) ss (fun B => g (B w)) 0 := by
  let R := radius ss
  have r : 0≤R := List.sum_nonneg fun x hx => by obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx; exact abs_nonneg s
  let cut (t : ℝ) := max (-R) (min R t)
  have clip (t : ℝ) (h : |t|≤R) : cut t=t := by simp [cut,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]
  have range (t : ℝ) : |cut t|≤R := abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  obtain ⟨c,cap⟩ := bounded R r
  have obs : Measurable (fun B : Score b => g (cut (B w))) := mg.comp (measurable_const.max (measurable_const.min (measurable_pi_apply w)))
  have replace := law C ss hd draw fit (fun B => g (cut (B w))) obs c (fun B => cap _ (range _))
  rw [←Lax641446Proofs.PrimaryScoreLaw.expectation _ ss w g mg bounded]
  refine Eq.trans ?_ (replace.trans ?_)
  · unfold Template.average
    apply Finset.sum_congr rfl
    intro s _
    apply congrArg (_ * ·)
    apply integral_congr_ae
    filter_upwards [bounded_score ss draw (decodeSeed d ss.length s)] with v hv
    rw [clip _ (hv w)]
  · apply integral_congr_ae
    filter_upwards [(Lax641446Proofs.PrimaryScoreLaw.probability (predicateLaw hd draw) ss).2] with B hB
    rw [clip _ (hB w)]

end
end Lax641446Proofs.DemandTemplate
