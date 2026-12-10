import Lax641446.SharedStages
import Lax641446Proofs.RedrawnSlot

namespace Lax641446Proofs.SharedStages
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.PrimaryHistories Lax641446.ScoreCapture Lax641446.FormulaCapture
open Lax641446.ForcedProjections Lax641446.ScoreFreezing Lax641446.FormulaComparisons
open Lax641446.ScoreAmplitudeBounds Lax641446.ScoreMarginals Lax641446.SharedStages
open Lax641446.ScoreCells
open Lax641446.PrimaryPresentations Lax641446.RedrawnSlot Lax641446.FiniteWeights
open Lax641446Proofs.ScoreErasureProduct
open scoped Classical
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

private theorem position_val (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count) :
    (position pre s post i).1.val=pre.length ∧ (position pre s post i).2.val=i.val := by
  induction pre with
  | nil => exact ⟨rfl,rfl⟩
  | cons a pre ih => exact ⟨congrArg Nat.succ ih.1,ih.2⟩

private theorem cast_position {js : List Stage} (pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post) (i : Fin s.count) :
    let p : HalfSlot js := eq.symm ▸ position pre s post i
    p.1.val=pre.length ∧ p.2.val=i.val := by subst js; exact position_val pre s post i

private theorem slot_ext {js : List Stage} {u v : HalfSlot js} (j : u.1.val=v.1.val) (i : u.2.val=v.2.val) : u=v := by
  rcases u with ⟨a,c⟩; rcases v with ⟨a',c'⟩
  obtain rfl : a=a' := Fin.ext j
  exact congrArg (Sigma.mk a) (Fin.ext i)

/--
---
conclusion: Lax641446.SharedStages.family
---
Index each actual funded test by its position in the stage list.
The chosen shared slots are exactly the second half in the labelled
array. Evenness and the two scale bounds give the sharp half-stage
normalization. Summing the coarse-to-fine estimates cancels the stage
count.
-/
theorem family {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix)
    (F : Lax641446.GapReduction.Formula) (g : Score (Z.tests F).bits → Bool) (mg : Measurable g)
    (ν : ℝ) (hn : 0≤ν) (low : Estimates Z.plan (Z.tests F) g ν) :
    ∃ D : Family Z.plan (Z.tests F).M, let P := (Z.tests F).sampler
      D.energy P (fun i x => D.response P g false i x-D.response P g true i x)≤2*Lax641446.FormulaSchedule.error q*ν := by
  let H := Z.plan
  let P := (Z.tests F).sampler
  let par := Z.calibration.funding hq
  let pre := fun j : Fin Z.calibration.stages => (before H j).map live
  let s := fun j : Fin Z.calibration.stages => live (choice H j)
  let post := fun j : Fin Z.calibration.stages => (afterStage H j).map live
  choose eq pos close using (fun j => Lax641446Proofs.ForcedProjections.shared_stage Z F g mg ν hn low j)
  let test := fun j : Fin Z.calibration.stages => (⟨pre j,s j,post j,eq j,(s j).count,pos j,id,none⟩ : Test H (Z.tests F).M)
  have len : H.history.length=Z.calibration.stages := (Lax641446Proofs.FundedHistory.stages H).1
  have level (j : Fin Z.calibration.stages) : (test j).pre.length=j.val := by
    change ((H.choices.reverse.take j.val).map live).length=j.val
    rw [List.length_map,List.length_take,List.length_reverse,H.length]
    exact Nat.min_eq_left j.isLt.le
  let e : Fin Z.calibration.stages ≃ Fin H.history.length := finCongr len.symm
  have size (j : Fin Z.calibration.stages) : (test j).count=halves H.history (e j) := by
    simp only [test,s,halves,Plan.history,choice,List.get_eq_getElem,List.getElem_map]
    rfl
  let idx : ((j : Fin Z.calibration.stages) × Fin (test j).count) ≃ HalfSlot H.history := Equiv.sigmaCongr (β₁:=fun j => Fin (test j).count) (β₂:=fun j => Fin (halves H.history j)) e (fun j => finCongr (size j))
  have labels (u : (j : Fin Z.calibration.stages) × Fin (test j).count) : label (test u.1) u.2=halvesEquiv (halves H.history) (.inr (idx u)) := by
    rcases u with ⟨j,i⟩
    apply congrArg (fun v : HalfSlot H.history => halvesEquiv (halves H.history) (.inr v))
    have p := cast_position (pre j) (s j) (post j) (eq j) i
    exact slot_ext (p.1.trans (level j)) p.2
  have split (j : Fin Z.calibration.stages) : H.choices.reverse=before H j++choice H j::afterStage H j := by
    simp only [before,afterStage,choice,List.getElem_cons_drop,List.take_append_drop]
  let paid := fun j => Lax641446Proofs.FundedHistory.at_stage H (before H j) (choice H j) (afterStage H j) (split j)
  have rates (j : Fin Z.calibration.stages) : (test j).stage.rate≤1/2 ∧ (test j).stage.rate≤par.e := by
    have z : (0:ℝ)≤(choice H j).replacement := by exact_mod_cast (paid j).rate_pos.le
    simpa only [test,s,live,min_eq_right ((paid j).rate_half.trans (by norm_num : (1:ℝ)/2≤1)),max_eq_right z] using And.intro (paid j).rate_half (paid j).rate_error
  have scales (j : Fin Z.calibration.stages) : 1/2≤(test j).count*(test j).stage.scale^2*par.p*par.stages ∧
      (test j).count*(test j).stage.scale^2*par.p*par.stages≤2 := by
    let S := choice H j
    obtain ⟨a,ha⟩ := (paid j).even
    have half : 2*(((S.slots/2:ℕ):ℝ))=(S.slots:ℝ) := by exact_mod_cast (show 2*(S.slots/2)=S.slots by change S.slots=a+a at ha; omega)
    have h : 2*((test j).count*(test j).stage.scale^2*par.p*par.stages)=par.p*(S.scale:ℝ)^2*par.stages*S.slots := by
      change 2*((S.slots/2:ℕ)*(S.scale:ℝ)^2*par.p*par.stages)=_
      rw [←half]; ring
    constructor
    · linarith only [h,(paid j).scale_lower]
    · linarith only [h,(paid j).scale_upper]
  let D : Family H (Z.tests F).M := ⟨test,level,fun _ => rfl,idx,labels,rates,scales⟩
  refine ⟨D,?_⟩
  let W := 2*Lax641446.FormulaSchedule.error q*ν
  have total : (∑ _ : Fin Z.calibration.stages, W/Z.calibration.stages)=W := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [show (Z.calibration.stages:ℝ)≠0 by exact_mod_cast Z.calibration.stages_pos.ne']
  dsimp only
  unfold Family.energy
  rw [Fintype.sum_sigma]
  change _≤W
  rw [←total]
  exact Finset.sum_le_sum (fun j _ => close j (exterior H.history) (fun i => label (test j) i))

private instance primaryPr (P : Sampler M k) (js : List Stage) (c : Coord (halves js)) : IsProbabilityMeasure (raw P.primary c) := by
  rcases c with ⟨i,d⟩; cases d <;> dsimp only [raw,field] <;> infer_instance

private theorem frozen_left (js : List Stage) (i : HalfSlot js) : halvesEquiv (halves js) (.inl i)∈exterior js := by
  rcases i with ⟨j,v⟩
  simp only [exterior,frozen,Finset.mem_filter,Finset.mem_univ,true_and]
  exact Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩

private theorem zero_frozen (P : Sampler M k) (js : List Stage) (f : Labels b k js → ℝ) (i : Slot (halves js)) (hi : i∈exterior js) (x : Labels b k js) :
    basic (raw P.primary) (exterior js) i f x=0 := by
  have mem : (i,true)∈background (exterior js) := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  simp only [basic,Finset.insert_eq_of_mem mem,sub_self]

private theorem live_sum (D : Family H M) (f : Slot (halves H.history) → ℝ)
    (zero : ∀ i, i∈exterior H.history → f i=0) : (∑ i, f i)=∑ u : Index D.test, f (D.slot u) := by
  rw [←(halvesEquiv (halves H.history)).sum_comp f,Fintype.sum_sum_type,Finset.sum_eq_zero (fun i _ => zero _ (frozen_left _ i)),zero_add]
  exact (D.indices.sum_comp (fun u => f (halvesEquiv (halves H.history) (.inr u)))).symm.trans
    (Finset.sum_congr rfl fun u _ => congrArg f (D.labels u).symm)

private theorem raw_regular (P : Sampler M k) (js : List Stage) (ss : List ℝ)
    (e : Slot (halves js) ≃ Fin ss.length) (g : Score b → Bool) (mg : Measurable g) :
    Regular (fun x : Labels b k js => indicator (g (Lax641446.PrimaryScoreCoordinates.score ss e (applyEach (read Program.eval) x)))) := by
  have m : Measurable (applyEach (read (h:=halves js) (Program.eval (b:=b) (k:=k)))) := measurable_pi_lambda _ fun c =>
    (Lax641446Proofs.PrimaryPresentations.laws P.primary Program.eval c).measurable.comp (measurable_pi_apply c)
  exact Lax641446Proofs.PrimaryHistories.boolean_regular _ (mg.comp ((Lax641446Proofs.PrimaryScoreCoordinates.score_m ss e).comp m))

private theorem basic_regular (P : Sampler M k) (js : List Stage) (f : Labels b k js → ℝ) (rf : Regular f)
    (i : Slot (halves js)) : Regular (basic (raw P.primary) (exterior js) i f) :=
  (Lax641446Proofs.ScoreMarginals.regular_reveal _ _ rf).sub (Lax641446Proofs.ScoreMarginals.regular_reveal _ _ rf)

private theorem response_regular (D : Family H M) (P : Sampler M k) (g : Score b → Bool) (mg : Measurable g)
    (fine : Bool) (i : Index D.test) : Regular (D.response P g fine i) := by
  let t := D.test i.1
  let n := if fine then t.pre.length+1 else t.pre.length
  let ρ := (Lax641446.FrozenScoreExperiment.law P 0 H.history).prod (t.extraLaw P)
  have p := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  have pr : IsProbabilityMeasure (t.extraLaw P) := by unfold Test.extraLaw freshLaw; infer_instance
  have pρ : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure ((Lax641446.FrozenScoreExperiment.law P 0 H.history).prod (t.extraLaw P)))
  have r := Lax641446Proofs.ForcedProjections.noise_range (H:=H) P t.pre.length n g mg
  have reg : Regular (Lax641446.AdjacentNoise.average (M:=M) H t.pre.length n g) := ⟨r.1,1,fun x => (abs_of_nonneg (r.2 x).1).le.trans (r.2 x).2⟩
  have full := Lax641446Proofs.PrimaryHistories.regular_average ρ (reg.comp (Lax641446Proofs.ForcedProjections.coupling t P).measurable)
  exact basic_regular P H.history _ (full.comp (measurable_id.prodMk measurable_const)) _

private theorem normalizing (r e c u : ℝ) (hr : 0≤r) (hh : r≤1/2) (he : r≤e) :
    (c-u)^2≤8*(((1-r)*c-u)^2+e*u^2) := by
  have h : 1/4≤(1-r)^2 := by nlinarith [sq_nonneg (1/2-r)]
  have s : r^2≤e := (show r^2≤r by nlinarith [mul_nonneg hr (sub_nonneg.mpr (show r≤1 by linarith))]).trans he
  have de : ((1-r)*(c-u))^2 ≤ 2*(((1-r)*c-u)^2+(r*u)^2) := by
    nlinarith only [sq_nonneg (((1-r)*c-u)-r*u)]
  nlinarith only [de,mul_le_mul_of_nonneg_right s (sq_nonneg u),mul_le_mul_of_nonneg_right h (sq_nonneg (c-u))]

private theorem renormalize (D : Family H M) (P : Sampler M k) (u c : Index D.test → Labels b k H.history → ℝ)
    (ru : ∀ i, Regular (u i)) (rc : ∀ i, Regular (c i)) (ν : ℝ) (hu : D.energy P u≤ν)
    (cost : D.energy P (fun i x => (1-(D.test i.1).stage.rate)*c i x-u i x)≤U.e*ν) :
    D.energy P (fun i x => c i x-u i x)≤16*U.e*ν := by
  let η := Measure.pi (raw (h:=halves H.history) P.primary)
  let r := fun i : Index D.test => (D.test i.1).stage.rate
  let d := fun i x => (1-r i)*c i x-u i x
  have rd (i) : Regular (d i) := ((rc i).scale (1-r i)).sub (ru i)
  let a := fun i => ∫ x, (d i x)^2 ∂η
  let b := fun i => ∫ x, (u i x)^2 ∂η
  have pt (i) : (∫ x, (c i x-u i x)^2 ∂η)≤8*(a i+U.e*b i) := by
    have ir := (rd i).sq.integrable η
    have iu := (ru i).sq.integrable η
    change _≤8*((∫ x, (d i x)^2 ∂η)+U.e*∫ x, (u i x)^2 ∂η)
    rw [←integral_const_mul,←integral_add ir (iu.const_mul U.e),←integral_const_mul]
    apply integral_mono (((rc i).sub (ru i)).sq.integrable η) ((ir.add (iu.const_mul U.e)).const_mul 8)
    intro x
    exact normalizing (r i) U.e _ _ (D.test i.1).stage.lower (D.rate i.1).1 (D.rate i.1).2
  change (∑ i, ∫ x, (c i x-u i x)^2 ∂η)≤_
  calc _ ≤ ∑ i, 8*(a i+U.e*b i) := Finset.sum_le_sum (fun i _ => pt i)
       _ = 8*(D.energy P d+U.e*D.energy P u) := by simp only [←Finset.mul_sum,Finset.sum_add_distrib,Family.energy,a,b,η]
       _ ≤ _ := by
         have hd : D.energy P d≤U.e*ν := cost
         linarith only [hd,mul_le_mul_of_nonneg_left hu U.e_pos.le]

set_option maxHeartbeats 1200000 in
/--
---
conclusion: Lax641446.SharedStages.transfer
---
Freeze the first half at each stage and enumerate the rest by the
distinguished slots. On the frozen half every amplitude increment
vanishes. The labelled energy and captured signal therefore count
exactly the active coordinates. The ordinary projection is the shared
projection times the shared probability. Its cumulative error and the
rate bounds give the coarse error. The adjacent-noise comparison gives
the fine error on the same array.
-/
theorem transfer {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix)
    (F : Lax641446.GapReduction.Formula) (g : Score (Z.tests F).bits → Bool) (mg : Measurable g)
    (low : Estimates Z.plan (Z.tests F) g (Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) g)) :
    let ν := Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) g
    let P := (Z.tests F).sampler
    let E := Lax641446.FormulaSchedule.error q
    let ss := Lax641446.FormulaDemand.scales Z.plan
    ∃ (D : Family Z.plan (Z.tests F).M) (e : Slot (halves Z.plan.history) ≃ Fin ss.length),
      let f := fun x => Lax641446.FiniteWeights.indicator (g (Lax641446.PrimaryScoreCoordinates.score ss e
        (Lax641446.PrimaryPresentations.applyEach (Lax641446.PrimaryPresentations.read Lax641446.ScoreCells.Program.eval) x)))
      let μ := Lax641446.PrimaryPresentations.raw (h:=halves Z.plan.history) P.primary
      let u := D.captured P f
      let c := D.response P g false
      let v := D.response P g true
      (∀ i, ss.get (e i)=(Z.plan.history.get i.1).scale) ∧
      (∀ x, localEnergy μ (exterior Z.plan.history) f x≤1/4) ∧
      D.energy P u≤ν ∧ Lax641446.FormulaSchedule.capture q*ν≤D.energy P (D.project P u) ∧
      D.energy P (fun i x => (1-(D.test i.1).stage.rate)*c i x-u i x)≤E*ν ∧
      D.energy P (fun i x => c i x-u i x)≤16*E*ν ∧
      D.energy P (fun i x => c i x-v i x)≤2*E*ν := by
  let H := Z.plan
  let P := (Z.tests F).sampler
  let ν := Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) g
  let μ := raw (h:=halves H.history) P.primary
  let η := Measure.pi μ
  let ss := Lax641446.FormulaDemand.scales H
  let fixed := exterior H.history
  obtain ⟨e,stage,captured⟩ := Lax641446Proofs.FrozenCapture.labelled Z F g mg low
  let f := fun x : Labels (Z.tests F).bits Z.calibration.common.queries H.history => indicator (g (Lax641446.PrimaryScoreCoordinates.score ss e (applyEach (read Program.eval) x)))
  obtain ⟨cond,upper,signal⟩ := captured (fun j => first (halves H.history j))
  have rf : Regular f := raw_regular P H.history ss e g mg
  let z := fun i => basic μ fixed i f
  have rz (i) : Regular (z i) := basic_regular P H.history f rf i
  have zero (i) (mem : i∈fixed) (x) : z i x=0 := zero_frozen P H.history f i mem x
  have expect : (∫ x, localEnergy μ fixed f x ∂η)=∑ i, ∫ x, (z i x)^2 ∂η := by
    let obs := fun i => reveal μ (background fixed) (fun y => (z i y)^2)
    have reg i := Lax641446Proofs.ScoreMarginals.regular_reveal μ (background fixed) (rz i).sq
    change (∫ x, ∑ i, obs i x ∂η)=_
    rw [integral_finsetSum Finset.univ (fun i _ => (reg i).integrable η)]
    exact Finset.sum_congr rfl fun i _ => Lax641446Proofs.ScoreMarginals.expectation μ (background fixed) (rz i).sq
  change (∫ x, localEnergy μ fixed f x ∂η)≤ν at upper
  rw [expect] at upper
  have hn : 0≤ν := (Finset.sum_nonneg fun i _ => integral_nonneg (fun x => sq_nonneg (z i x))).trans upper
  obtain ⟨D,fine⟩ := family Z F g mg ν hn low
  let u := D.captured P f
  let c := D.response P g false
  have hu : D.energy P u≤ν := by
    rw [live_sum D _ (fun i hi => by simp only [zero i hi,zero_pow (by decide : 2≠0),integral_zero])] at upper
    exact upper
  have hs : Lax641446.FormulaSchedule.capture q*ν≤D.energy P (D.project P u) := by
    change Lax641446.FormulaSchedule.capture q*ν≤∑ i, ∫ y, (reveal μ (both fixed i) (z i) y)^2 ∂η at signal
    rw [live_sum D _ (fun i hi => by simp [reveal,zero i hi])] at signal
    exact signal
  let embed (j : Fin Z.calibration.stages) : Fin (D.test j).count ↪ Slot (halves H.history) := ⟨fun i => D.slot ⟨j,i⟩,by
    intro i i' eq
    change label (D.test j) i=label (D.test j) i' at eq
    rw [D.labels (⟨j,i⟩ : Index D.test),D.labels (⟨j,i'⟩ : Index D.test)] at eq
    exact Fin.ext (congrArg (fun a : Index D.test => a.2.val) (D.indices.injective (Sum.inr.inj ((halvesEquiv _).injective eq))))⟩
  have adjusted (j : Fin Z.calibration.stages) (i : Fin (D.test j).count) (x) :
      basic μ fixed (embed j i) (averaged H P j g) x=(1-(D.test j).stage.rate)*c ⟨j,i⟩ x := by
    let t := D.test j
    have time : ordinary t P g t.pre.length=averaged H P j g := by
      unfold ordinary averaged
      rw [D.level j]
      rfl
    rw [←time]
    exact congrFun (Lax641446Proofs.RedrawnSlot.projection t P (D.shared j) i g mg t.pre.length fixed) x
  have cost : D.energy P (fun i x => (1-(D.test i.1).stage.rate)*c i x-u i x)≤Lax641446.FormulaSchedule.error q*ν := by
    have bound := Lax641446Proofs.PrimaryHistories.projection_error Z F g mg ν low e stage fixed (fun j => Finset.univ.map (embed j))
    dsimp only at bound
    simp only [Finset.sum_map] at bound
    unfold Family.energy
    rw [Fintype.sum_sigma]
    apply le_trans (le_of_eq ?_) bound
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards with x
    change ((1-(D.test j).stage.rate)*c ⟨j,i⟩ x-u ⟨j,i⟩ x)^2=(u ⟨j,i⟩ x-basic μ fixed (embed j i) (averaged H P j g) x)^2
    exact (show ((1-(D.test j).stage.rate)*c ⟨j,i⟩ x-u ⟨j,i⟩ x)^2=(u ⟨j,i⟩ x-(1-(D.test j).stage.rate)*c ⟨j,i⟩ x)^2 by ring).trans (congrArg (fun v => (u ⟨j,i⟩ x-v)^2) (adjusted j i x).symm)
  exact ⟨D,e,stage,cond,hu,hs,cost,renormalize D P u c (fun i => rz (D.slot i)) (response_regular D P g mg false) ν hu cost,fine⟩

end
end Lax641446Proofs.SharedStages
