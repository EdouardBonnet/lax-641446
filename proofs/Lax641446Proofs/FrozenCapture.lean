import Lax641446.FrozenCapture
import Lax641446Proofs.FormulaComparisons
import Lax641446Proofs.PrimaryPresentations
import Mathlib.Logic.Equiv.Fintype

namespace Lax641446Proofs.FrozenCapture
open MeasureTheory Lax641446.ScoreFreezing Lax641446.ScoreCapture Lax641446.ScoreMarginals
open Lax641446.PrimaryScoreCoordinates Lax641446.RoundedScores Lax641446.ExteriorSelection
open Lax641446.FiniteWeights Lax641446.FormulaSchedule Lax641446.FormulaComparisons Lax641446.FrozenCapture
open scoped Classical
noncomputable section
variable {b n : ℕ} {h : Fin n → ℕ}

private def coordinates (p : Equiv.Perm (Slot h)) : Equiv.Perm (Coord h) := p.prodCongr (Equiv.refl Bool)
private def permute (b : ℕ) (p : Equiv.Perm (Slot h)) : Sample b h ≃ᵐ Sample b h :=
  (MeasurableEquiv.piCongrLeft (fun c : Coord h => Value b c.2) (coordinates p)).symm

private theorem permute_apply (p : Equiv.Perm (Slot h)) (x : Sample b h) (c : Coord h) :
    permute b p x c = x (p c.1,c.2) := rfl

private theorem preserving (P : Law (Predicate b)) (p : Equiv.Perm (Slot h)) :
    MeasurePreserving (permute b p) (Measure.pi (entry (h:=h) P)) (Measure.pi (entry P)) := by
  have pr (c : Coord h) : IsProbabilityMeasure (entry P c) := by cases c with | mk _ d => cases d <;> dsimp only [entry,atom] <;> infer_instance
  exact (measurePreserving_piCongrLeft (entry (h:=h) P) (coordinates p)).symm

theorem score_sum (ss : List ℝ) (e : Slot h ≃ Fin ss.length) (x : Sample b h) (w : Assignment b) :
    score ss e x w = ∑ i : Slot h, ss.get (e i)*x (i,true)*indicator (x (i,false) w) := by
  let f (j : Fin ss.length) := ss.get j*x (e.symm j,true)*indicator (x (e.symm j,false) w)
  have eq := e.sum_comp f
  simp only [score,addSlots,Pi.zero_apply,zero_add]
  change (∑ j, f j)=_
  rw [←eq]
  exact Finset.sum_congr rfl (fun i _ => congrArg (fun j : Slot h => ss.get (e i)*x (j,true)*indicator (x (j,false) w)) (e.symm_apply_apply i))

private theorem symmetric (ss : List ℝ) (e : Slot h ≃ Fin ss.length) (p : Equiv.Perm (Slot h))
    (same : ∀ i, ss.get (e (p i))=ss.get (e i)) (x : Sample b h) : score ss e (permute b p x)=score ss e x := by
  funext w
  rw [score_sum,score_sum]
  have eq := Equiv.sum_comp p (fun i => ss.get (e i)*x (i,true)*indicator (x (i,false) w))
  simpa only [permute_apply,same] using eq

private theorem reindex (P : Law (Predicate b)) (p : Equiv.Perm (Slot h)) (f : Sample b h → ℝ) (unchanged : ∀ x, f (permute b p x)=f x)
    (A B : Finset (Coord h)) (sets : ∀ c, c∈A ↔ coordinates p c∈B) (x : Sample b h) :
    reveal (entry P) A f (permute b p x)=reveal (entry P) B f x := by
  have mp := preserving P p
  let g (y : Sample b h) := f (splice A (permute b p x) y)
  change (∫ y, g y ∂Measure.pi (entry P))=_
  rw [←mp.integral_comp' g]
  apply integral_congr_ae
  filter_upwards with y
  have eq : splice A (permute b p x) (permute b p y) = permute b p (splice B x y) := by
    funext c
    change (if c∈A then x (coordinates p c) else y (coordinates p c))=(if coordinates p c∈B then x (coordinates p c) else y (coordinates p c))
    by_cases z : c∈A
    · simp [z,(sets c).mp z]
    · simp [z,mt (sets c).mpr z]
  change f (splice A (permute b p x) (permute b p y))=f (splice B x y)
  rw [eq,unchanged]

private theorem transpose (u v : (j : Fin n) → Half (h j)) :
    ∃ p : Equiv.Perm (Slot h), (∀ i, (p i).1=i.1) ∧ ∀ i, i∈frozen u ↔ p i∈frozen v := by
  have card (j : Fin n) : Fintype.card ↥(u j).val=Fintype.card ↥(v j).val := by
    simp only [Fintype.card_coe]
    exact (Finset.mem_powersetCard.mp (u j).property).2.trans (Finset.mem_powersetCard.mp (v j).property).2.symm
  let d (j : Fin n) : ↥(u j).val ≃ ↥(v j).val := Fintype.equivOfCardEq (card j)
  let p (j : Fin n) : Equiv.Perm (Fin (2*h j)) := (d j).extendSubtype
  refine ⟨Equiv.sigmaCongrRight p,fun _ => rfl,?_⟩
  rintro ⟨j,i⟩
  change Sigma.mk j i∈frozen u ↔ Sigma.mk j (p j i)∈frozen v
  simp only [frozen,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun hi => (d j).extendSubtype_mem i hi,fun hi => by by_contra no; exact (d j).extendSubtype_not_mem i no hi⟩

private theorem same_energy (P : Law (Predicate b)) (ss : List ℝ) (e : Slot h ≃ Fin ss.length) (s : Fin n → ℝ)
    (stage : ∀ i, ss.get (e i)=s i.1) (g : Score b → ℝ) (u v : (j : Fin n) → Half (h j)) :
    fixed P (fun x => g (score ss e x)) u = fixed P (fun x => g (score ss e x)) v := by
  obtain ⟨p,level,mem⟩ := transpose u v
  let f (x : Sample b h) := g (score ss e x)
  have unchanged (x) : f (permute b p x)=f x := congrArg g (symmetric ss e p (fun i => by rw [stage,stage,level]) x)
  have pres (i : Slot h) (c : Coord h) : c∈present (frozen u) i ↔ coordinates p c∈present (frozen v) (p i) := by
    rcases c with ⟨j,b⟩
    simp [present,coordinates,mem j]
  have all (i : Slot h) (c : Coord h) : c∈both (frozen u) i ↔ coordinates p c∈both (frozen v) (p i) := by
    rcases c with ⟨j,b⟩
    simp only [both,Finset.mem_insert,pres,coordinates,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,Prod.mk.injEq,Equiv.apply_eq_iff_eq]
  let energy (a : (j : Fin n) → Half (h j)) (i : Slot h) := ∫ x,
    (reveal (entry P) (both (frozen a) i) f x-reveal (entry P) (present (frozen a) i) f x)^2 ∂Measure.pi (entry P)
  have move (i : Slot h) : energy u i=energy v (p i) := by
    let k := fun x => (reveal (entry P) (both (frozen u) i) f x-reveal (entry P) (present (frozen u) i) f x)^2
    change (∫ x, k x ∂Measure.pi (entry P))=_
    rw [←(preserving P p).integral_comp' k]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [k,Function.comp_apply]
    rw [reindex P p f unchanged _ _ (all i) x,reindex P p f unchanged _ _ (pres i) x]
  change (∑ i, energy u i)=∑ i, energy v i
  simp only [move]
  exact Equiv.sum_comp p (energy v)

/--
---
conclusion: Lax641446.FrozenCapture.invariant
---
Extend bijections of the two frozen halves to permutations at each
stage. The product law and score are invariant under this simultaneous
renaming of presentations and amplitudes. Renaming commutes with
conditional integration, so each squared increment is carried to its
corresponding increment. Their sum is constant over all freeze masks.
-/
theorem invariant (P : Law (Predicate b)) (ss : List ℝ) (e : Slot h ≃ Fin ss.length)
    (s : Fin n → ℝ) (stage : ∀ i, ss.get (e i)=s i.1) (g : Score b → ℝ) (u : (j : Fin n) → Half (h j)) :
    captured (entry P) (fun x => g (score ss e x))=fixed P (fun x => g (score ss e x)) u := by
  change Lax641446.EntropyRounding.mean (freezeLaw h) (fixed P (fun x => g (score ss e x)))=_
  rw [show fixed P (fun x => g (score ss e x))=fun _ => fixed P (fun x => g (score ss e x)) u from funext (fun v => same_energy P ss e s stage g v u)]
  exact Lax641446Proofs.PrefixLaws.mean_const _ _

/--
---
conclusion: Lax641446.FrozenCapture.source
---
The demand enumeration assigns the same scale to all slots at a stage.
The captured-energy estimate from a low-cost lookup therefore applies
to each prescribed collection of frozen halves.
-/
theorem source {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (g : Score (Z.tests F).bits → Bool) (ν : ℝ) (low : Estimates Z.plan (Z.tests F) g ν) :
    let js := Z.plan.history
    let P := Lax641446.DemandTemplate.predicateLaw (Z.tests F).publicSeeds.positive (Z.tests F).publicSeeds.primary
    ∃ e : Slot (Lax641446.FormulaCapture.halves js) ≃ Fin (Lax641446.FormulaDemand.scales Z.plan).length,
      (∀ i, (Lax641446.FormulaDemand.scales Z.plan).get (e i)=(js.get i.1).scale) ∧
      ∀ u, Lax641446.FormulaSchedule.capture q*ν≤fixed P (fun x => indicator (g (score (Lax641446.FormulaDemand.scales Z.plan) e x))) u := by
  obtain ⟨e,same,bound⟩ := low.primary.signal
  exact ⟨e,same,fun u => bound.trans_eq (invariant _ _ e (fun j => (Z.plan.history.get j).scale) same (fun x => indicator (g x)) u)⟩

/--
---
conclusion: Lax641446.FrozenCapture.labelled
---
Read each full primary program as a predicate and leave its amplitude
unchanged. This product map commutes with every reveal. The centered
components have conditional total energy at most a quarter and mean
energy at most the actual lookup variance. Their projections give the
captured signal for each fixed schedule of frozen labelled programs.
-/
theorem labelled {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (g : Score (Z.tests F).bits → Bool) (mg : Measurable g)
    (low : Estimates Z.plan (Z.tests F) g (Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) g)) :
    let E := Z.tests F
    let js := Z.plan.history
    let ss := Lax641446.FormulaDemand.scales Z.plan
    let ν := Lax641446.FormulaHistory.variance E (Z.grid F) g
    let μ := Lax641446.PrimaryPresentations.raw (h:=Lax641446.FormulaCapture.halves js) E.sampler.primary
    let read := Lax641446.PrimaryPresentations.applyEach (Lax641446.PrimaryPresentations.read (h:=Lax641446.FormulaCapture.halves js) (Lax641446.ScoreCells.Program.eval (b:=E.bits) (k:=Z.calibration.common.queries)))
    ∃ e : Slot (Lax641446.FormulaCapture.halves js) ≃ Fin ss.length, (∀ i, ss.get (e i)=(js.get i.1).scale) ∧
      ∀ u, let U := frozen u
           let f := fun x => indicator (g (score ss e (read x)))
           (∀ x, Lax641446.ScoreAmplitudeBounds.localEnergy μ U f x≤1/4) ∧
           (∫ x, Lax641446.ScoreAmplitudeBounds.localEnergy μ U f x ∂Measure.pi μ)≤ν ∧
           Lax641446.FormulaSchedule.capture q*ν≤∑ i : Slot (Lax641446.FormulaCapture.halves js), ∫ x,
             (reveal μ (both U i) (Lax641446.ScoreAmplitudeBounds.basic μ U i f) x)^2 ∂Measure.pi μ := by
  let E := Z.tests F
  let H := Z.plan
  let ss := Lax641446.FormulaDemand.scales H
  let a := Lax641446.FormulaCapture.halves H.history
  let Q := E.sampler.primary
  let r := Lax641446.ScoreCells.Program.eval (b:=E.bits) (k:=Z.calibration.common.queries)
  let P := Lax641446.PrefixLaws.mapLaw Q r
  let μ := Lax641446.PrimaryPresentations.raw (h:=a) Q
  let η := entry (h:=a) P
  let key := Lax641446.PrimaryPresentations.read (h:=a) r
  let read := Lax641446.PrimaryPresentations.applyEach key
  let pg := Lax641446.DemandTemplate.predicateLaw E.publicSeeds.positive E.publicSeeds.primary
  have sameLaw : pg=P := by
    unfold pg P Q r
    rw [Lax641446Proofs.FormulaDemand.predicate E,E.sampler.primary_law]
    change Lax641446.PrefixLaws.productLaw (Lax641446.PrefixLaws.mixture (Lax641446.PrimitiveFamily.system E.D)) _=Lax641446.PrefixLaws.productLaw (Lax641446.PrefixLaws.mixture E.M.system) _
    rw [E.source,E.length_eq]
  let ν := Lax641446.FormulaHistory.variance E (Z.grid F) g
  obtain ⟨e,se,cap⟩ := source Z F g ν low
  refine ⟨e,se,?_⟩
  intro u
  let U := frozen u
  let J := fun x : Sample E.bits a => g (score ss e x)
  let f := fun x => indicator (J x)
  let pulled := fun x => f (read x)
  have lμ (c : Coord a) : IsProbabilityMeasure (μ c) := by rcases c with ⟨_,d⟩; cases d <;> dsimp only [μ,Lax641446.PrimaryPresentations.raw,Lax641446.PrimaryPresentations.field] <;> infer_instance
  have lη (c : Coord a) : IsProbabilityMeasure (η c) := by rcases c with ⟨_,d⟩; cases d <;> dsimp only [η,entry,atom] <;> infer_instance
  have mp : MeasurePreserving read (Measure.pi μ) (Measure.pi η) := measurePreserving_pi μ η (Lax641446Proofs.PrimaryPresentations.laws Q r)
  have mJ : Measurable J := mg.comp (Lax641446Proofs.PrimaryScoreCoordinates.score_m ss e)
  have mf : Measurable f := (measurable_of_finite indicator).comp mJ
  have bound (x) : |f x|≤1 := by cases j : J x <;> simp [f,j,indicator]
  have reg : Lax641446Proofs.ScoreErasureProduct.Regular f := ⟨mf,1,bound⟩
  let G := Z.grid F
  let mean := (Lax641446.FormulaDemand.template E G).average (fun s v => indicator (g (Lax641446.FormulaDemand.score E G s v)))
  let value := fun x => indicator (g x)
  have mv : Measurable value := (measurable_of_finite indicator).comp mg
  have bc x : |value x|≤1 := by cases eq : g x <;> simp [value,eq,indicator]
  have left := Lax641446Proofs.DemandTemplate.law G.coding ss E.publicSeeds.positive E.publicSeeds.primary G.fit value mv 1 bc
  change mean=∫ x, value x ∂Lax641446.PrimaryScoreLaw.demand pg ss at left
  rw [sameLaw] at left
  have center : (∫ x, pulled x ∂Measure.pi μ)=mean :=
    (Lax641446Proofs.PrimaryPresentations.pushed mp f mf).trans ((Lax641446Proofs.PrimaryScoreCoordinates.demand_law P ss e value mv 1 bc).trans left.symm)
  have upper := Lax641446Proofs.ScoreAmplitudeBounds.fixed_mean μ U (fun x => J (read x)) (mJ.comp mp.measurable)
  change (∫ x, Lax641446.ScoreAmplitudeBounds.localEnergy μ U pulled x ∂Measure.pi μ)≤(∫ x, pulled x ∂Measure.pi μ)*(1-∫ x, pulled x ∂Measure.pi μ) at upper
  rw [center] at upper
  refine ⟨Lax641446Proofs.ScoreAmplitudeBounds.conditional μ U _ (mJ.comp mp.measurable),upper,?_⟩
  have per (i : Slot a) : (∫ x, (reveal μ (both U i) (Lax641446.ScoreAmplitudeBounds.basic μ U i pulled) x)^2 ∂Measure.pi μ) =
      ∫ y, (reveal η (both U i) f y-reveal η (present U i) f y)^2 ∂Measure.pi η := by
    simp only [Lax641446Proofs.ScoreAmplitudeBounds.tower μ U i pulled (mf.comp mp.measurable) 1 (fun y => bound (read y)),pulled,read,Lax641446Proofs.PrimaryPresentations.reveal_map μ η key (Lax641446Proofs.PrimaryPresentations.laws Q r) _ f mf]
    have m := Lax641446Proofs.ScoreMarginals.regular_reveal η
    exact Lax641446Proofs.PrimaryPresentations.pushed mp _ (((m _ reg).sub (m _ reg)).sq.1)
  change Lax641446.FormulaSchedule.capture q*ν≤∑ i, ∫ x, (reveal μ (both U i) (Lax641446.ScoreAmplitudeBounds.basic μ U i pulled) x)^2 ∂Measure.pi μ
  simp only [per]
  have sig := cap u
  change Lax641446.FormulaSchedule.capture q*ν≤fixed pg f u at sig
  rw [sameLaw] at sig; exact sig

end
end Lax641446Proofs.FrozenCapture
