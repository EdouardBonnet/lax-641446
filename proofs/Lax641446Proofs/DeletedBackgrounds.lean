import Lax641446.DeletedBackgrounds
import Mathlib.Tactic

namespace Lax641446Proofs.DeletedBackgrounds
open MeasureTheory Lax641446.DeletedBackgrounds Lax641446.RoundedScores
open scoped Classical
noncomputable section
variable {X Y D : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace D] {b : ℕ}

theorem score_m {n : ℕ} (B : X → Score b) (V : X → Y → Score b) (mB : Measurable B)
    (mV : Measurable (Function.uncurry V)) :
    Measurable (fun z : X × (Fin n → Y) => score B V z.1 z.2) := by
  apply (mB.comp measurable_fst).add
  exact Finset.measurable_fun_sum _ fun i _ => mV.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

private theorem obs_m {n : ℕ} (B : X → Score b) (V : X → Y → Score b) (C : X → D)
    (mB : Measurable B) (mV : Measurable (Function.uncurry V)) (mC : Measurable C) :
    Measurable (observe (n := n) B V C) := (score_m B V mB mV).prodMk (mC.comp measurable_fst)

private instance draws_prob (n : ℕ) (ρ : Measure Y) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (draws n ρ) := by
  unfold draws; infer_instance

/--
---
conclusion: Lax641446.DeletedBackgrounds.independent
---
Single out the chosen coordinate in the independent product and move it
last. The other coordinates and the earlier data give a background with
a law independent of the chosen index. Mapping them to the deleted
score and the preceding partition leaves the chosen draw independent.
-/
theorem independent {X Y D : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace D] {b : ℕ}
    (n : ℕ) (μ : Measure X) [IsProbabilityMeasure μ] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (B : X → Score b) (V : X → Y → Score b) (C : X → D) (mB : Measurable B)
    (mV : Measurable (Function.uncurry V)) (mC : Measurable C) (i : Fin (n+1)) :
    MeasurePreserving (fun z : X × (Fin (n+1) → Y) => ((remaining B V i z.1 z.2,C z.1),z.2 i))
      (μ.prod (draws (n+1) ρ)) ((kernel n μ ρ B V C).prod ρ) := by
  have split := (Measure.measurePreserving_swap (μ := ρ) (ν := draws n ρ)).comp (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ρ) i)
  have assoc := (measurePreserving_prodAssoc μ (draws n ρ) ρ).symm.comp ((MeasurePreserving.id μ).prod split)
  have save := (obs_m (n := n) B V C mB mV mC).measurePreserving (μ.prod (draws n ρ))
  exact (save.prod (MeasurePreserving.id ρ)).comp assoc

theorem join {r n : ℕ} (ρ : Measure Y) [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun z : (Fin r → Y) × (Fin n → Y) => fun i : Fin (r+n) =>
      Sum.elim z.1 z.2 (finSumFinEquiv.symm i)) ((draws r ρ).prod (draws n ρ)) (draws (r+n) ρ) := by
  have a := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin r ⊕ Fin n => ρ)
  have e := measurePreserving_piCongrLeft (fun _ : Fin (r+n) => ρ) (finSumFinEquiv (m := r) (n := n))
  convert e.comp a using 1 <;> try rfl
  funext z i
  obtain ⟨k,rfl⟩ := (finSumFinEquiv (m := r) (n := n)).surjective i
  rw [Function.comp_apply,MeasurableEquiv.piCongrLeft_apply_apply,Equiv.symm_apply_apply]
  cases k <;> rfl

/--
---
conclusion: Lax641446.DeletedBackgrounds.subbatch
---
First include all untested draws in the exterior. Its score after
deleting the whole tested batch determines the orientation, so it is
independent of the selected tested draw. After forgetting the
orientation, concatenating the untested and remaining tested vectors
restores the ordinary deleted-slot law.
-/
theorem subbatch {X Y D : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace D] {b : ℕ} {E : Type} [MeasurableSpace E]
    (n r : ℕ) (μ : Measure X) [IsProbabilityMeasure μ] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (B : X → Score b) (V : X → Y → Score b) (C : X → D) (sign : X → Score b → E)
    (mB : Measurable B) (mV : Measurable (Function.uncurry V)) (mC : Measurable C)
    (ms : Measurable (Function.uncurry sign)) (i : Fin (n+1)) :
    MeasurePreserving (fun z : (X × (Fin r → Y)) × (Fin (n+1) → Y) =>
      let A := score B V z.1.1 z.1.2
      ((A + ∑ k, V z.1.1 (z.2 (i.succAbove k)),C z.1.1,sign z.1.1 A),z.2 i))
      (((μ.prod (draws r ρ)).prod (draws (n+1) ρ))) ((extended n r μ ρ B V C sign).prod ρ) ∧
    MeasurePreserving (fun z : Score b × D × E => (z.1,z.2.1)) (extended n r μ ρ B V C sign)
      (kernel (r+n) μ ρ B V C) := by
  let A (z : X × (Fin r → Y)) := score B V z.1 z.2
  let T (z : X × (Fin r → Y)) (y : Y) := V z.1 y
  let K (z : X × (Fin r → Y)) := (C z.1,sign z.1 (A z))
  have ma : Measurable A := score_m B V mB mV
  have mt : Measurable (Function.uncurry T) := mV.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have mk : Measurable K := (mC.comp measurable_fst).prodMk (ms.comp (measurable_fst.prodMk ma))
  refine ⟨Lax641446.DeletedBackgrounds.independent n _ ρ A T K ma mt mk i,?_⟩
  have mo := obs_m (n := n) A T K ma mt mk
  let forget (z : Score b × D × E) := (z.1,z.2.1)
  have mf : Measurable forget := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have j := (join (r := r) (n := n) ρ)
  let merge (z : (X × (Fin r → Y)) × (Fin n → Y)) := (z.1.1,fun i : Fin (r+n) => Sum.elim z.1.2 z.2 (finSumFinEquiv.symm i))
  have mp : MeasurePreserving merge (((μ.prod (draws r ρ)).prod (draws n ρ))) (μ.prod (draws (r+n) ρ)) :=
    ((MeasurePreserving.id μ).prod j).comp (measurePreserving_prodAssoc μ (draws r ρ) (draws n ρ))
  have eq : forget ∘ observe A T K = observe B V C ∘ merge := by
    funext z
    refine Prod.ext ?_ (by rfl)
    change (B z.1.1 + ∑ k, V z.1.1 (z.1.2 k)) + ∑ k, V z.1.1 (z.2 k) = B z.1.1 + ∑ k, V z.1.1 (Sum.elim z.1.2 z.2 (finSumFinEquiv.symm k))
    rw [add_assoc]
    congr 1
    rw [←Equiv.sum_comp finSumFinEquiv]
    simp [Fintype.sum_sum_type]
  constructor
  · exact mf
  · change ((((μ.prod (draws r ρ)).prod (draws n ρ))).map (observe A T K)).map forget = _
    rw [Measure.map_map mf mo,eq,←Measure.map_map (obs_m B V C mB mV mC) mp.measurable,mp.map_eq]
    rfl

/--
---
conclusion: Lax641446.DeletedBackgrounds.response
---
For a prescribed predicate and amplitude, integrate the centered coarse
lookup against the marginal law of the deleted background. This law is
the same for every slot. A zero predicate changes no score, making the
lookup constant in amplitude and its centered response zero.
-/
theorem response {X Y D : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace D] {b : ℕ}
    (n : ℕ) (μ : Measure X) [IsProbabilityMeasure μ] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (B : X → Score b) (V : X → Y → Score b) (C : X → D) (mB : Measurable B)
    (mV : Measurable (Function.uncurry V)) (mC : Measurable C) (amps : Measure ℝ) [IsProbabilityMeasure amps]
    (φ : D → Score b → ℝ) (mφ : Measurable (Function.uncurry φ)) (s : ℝ)
    (i : Fin (n+1)) (r : Lax641446.ExteriorSelection.Predicate b) (a : ℝ) :
    (∫ z : X × (Fin (n+1) → Y), centered amps φ s r a (remaining B V i z.1 z.2,C z.1)
      ∂μ.prod (draws (n+1) ρ)) = ∫ z, centered amps φ s r a z ∂kernel n μ ρ B V C ∧
    (∀ z, centered amps φ s (fun _ => false) a z = 0) := by
  have prob : IsProbabilityMeasure (kernel n μ ρ B V C) := Measure.isProbabilityMeasure_map (obs_m B V C mB mV mC).aemeasurable
  have factor := Lax641446.DeletedBackgrounds.independent n μ ρ B V C mB mV mC i
  have bd := (measurePreserving_fst (μ := kernel n μ ρ B V C) (ν := ρ)).comp factor
  have mt : Measurable (fun v : (Score b × D) × ℝ => translate s v.2 r v.1.1) := by
    apply measurable_pi_lambda
    intro w
    exact ((measurable_pi_apply w).comp (measurable_fst.comp measurable_fst)).add ((measurable_const.mul measurable_snd).mul measurable_const)
  have m : Measurable (fun v : (Score b × D) × ℝ => φ v.1.2 (translate s v.2 r v.1.1)) :=
    mφ.comp ((measurable_snd.comp measurable_fst).prodMk mt)
  have mc : Measurable (centered amps φ s r a) :=
    ((m.comp (measurable_id.prodMk measurable_const)).sub m.stronglyMeasurable.integral_prod_right'.measurable).div_const s
  constructor
  · rw [←bd.map_eq,integral_map bd.measurable.aemeasurable mc.aestronglyMeasurable]
    rfl
  · intro z
    have zero (t : ℝ) : translate s t (fun _ : Assignment b => false) z.1 = z.1 := by
      funext w; simp [translate,Lax641446.FiniteWeights.indicator]
    simp [centered,zero]

end
end Lax641446Proofs.DeletedBackgrounds
