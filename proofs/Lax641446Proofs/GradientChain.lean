import Lax641446.GradientChain
import Lax641446Proofs.HistoryGradients
import Lax641446Proofs.FormulaComparisons

namespace Lax641446Proofs.GradientChain
open MeasureTheory Lax641446.ScoreHistory Lax641446.HistoryNoise Lax641446.ScoreKeys Lax641446.ScoreCells
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.CellSmoothing Lax641446.HistoryGradients
open Lax641446.HistoryProjection Lax641446.CumulativeComparison Lax641446.ScoreStageOrientation
open Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.PresentedTrials Lax641446.FormulaComparisons
open Lax641446.GradientChain Lax641446Proofs.ScoreErasureProduct
open scoped Classical
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters}
local instance namesSpace (b a : ℕ) : MeasurableSpace (Names b a) := ⊤
local instance namesDiscrete (b a : ℕ) : DiscreteMeasurableSpace (Names b a) := ⟨fun _ => trivial⟩

private theorem label_m (js : List Stage) (t : ℕ) (w : Assignment b) :
    Measurable (fun z : WorldPair M k js => label js t z w) := by
  let read (o : Names b (endSize k 0 js)) := Lax641446.GradientChain.normalize _ (Lax641446.HistoryVariation.project k 0 js t (cell o w))
  have eq (z : WorldPair M k js) : label js t z w=read (ending Fin.elim0 js z.1.2) :=
    congrArg (Lax641446.GradientChain.normalize _) (Lax641446Proofs.HistoryVariation.ancestor Fin.elim0 js t z.1.2 w).symm
  rw [funext eq]
  exact (measurable_of_finite read).comp ((Lax641446Proofs.CumulativeComparison.end_m Fin.elim0 js).comp (measurable_snd.comp measurable_fst))

private theorem sampled_reg (H : Plan U k) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h) (t : ℕ) (i : Fin (count k H.history t)) :
    Regular (Lax641446.GradientAverages.atZero (H.radius t) i (Lax641446.HistoryGradients.lookup
      (base (M:=M) H.history t t) (label H.history t) h)) := by
  apply Lax641446Proofs.HistoryGradients.derivative_regular _ (((Lax641446Proofs.FundedHistory.stages H).2.2.2 _).1)
  · exact Lax641446Proofs.HistoryGradients.lookup_m _ _ _ (Lax641446Proofs.HistoryProjection.base_m H P t t) (label_m H.history t) mh
  · intro z
    change |Lax641446.FiniteWeights.indicator _|≤1
    cases h _ <;> norm_num [Lax641446.FiniteWeights.indicator]

theorem vector_regular (H : Plan U k) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h) (t : ℕ) (i : Fin (count k H.history t)) :
    Regular (fun x => vector (M:=M) H h t x i) := by
  let η := noiseLaw k 0 H.history H.radius
  have : IsProbabilityMeasure η := (Lax641446Proofs.HistoryNoise.support (M:=M) k 0 H.history H.radius (fun j => ((Lax641446Proofs.FundedHistory.stages H).2.2.2 j).1)).1
  exact Lax641446Proofs.HistoryGradients.average_regular η (sampled_reg H P h mh t i)

/--
---
conclusion: Lax641446.GradientChain.marked
---
Condition the signed coordinate derivative on the two histories. For
each cell restrict their law to its marking event before applying the
absolute-value inequality. The independent numerical noises keep
their full law. Summing over cells yields the charged variation.
-/
theorem marked (H : Plan U k) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h)
    (j : ℕ) (mark : Fin (count k H.history (j+1)) → Set (Lax641446.FrozenScoreExperiment.Sample M k 0 H.history)) :
    (∑ i, ∫ x in mark i, |vector (M:=M) H h (j+1) x i| ∂Lax641446.FrozenScoreExperiment.law P 0 H.history) ≤
      Lax641446.HistoryVariation.variation H P j (fun i => Prod.fst ⁻¹' mark i) h := by
  let μ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let η := noiseLaw k 0 H.history H.radius
  have pμ : IsProbabilityMeasure μ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  have pη : IsProbabilityMeasure η := (Lax641446Proofs.HistoryNoise.support (M:=M) k 0 H.history H.radius (fun t => ((Lax641446Proofs.FundedHistory.stages H).2.2.2 t).1)).1
  apply Finset.sum_le_sum
  intro i _
  let D := Lax641446.GradientAverages.atZero (H.radius (j+1)) i (Lax641446.HistoryGradients.lookup
    (base (M:=M) H.history (j+1) (j+1)) (label H.history (j+1)) h)
  have reg : Regular D := sampled_reg H P h mh (j+1) i
  have it := reg.integrable ((μ.restrict (mark i)).prod η)
  have sets : (Prod.fst ⁻¹' mark i : Set (WorldPair M k H.history))=mark i ×ˢ Set.univ := by ext z; simp
  change (∫ x, |∫ r, D (x,r) ∂η| ∂μ.restrict (mark i)) ≤ ∫ z, |D z| ∂(μ.prod η).restrict (Prod.fst ⁻¹' mark i)
  rw [sets,←Measure.restrict_prod_eq_prod_univ,integral_prod _ it.abs]
  exact integral_mono it.integral_prod_left.abs it.abs.integral_prod_left fun _ => abs_integral_le_integral_abs

private theorem prefix_size (k l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage) :
    Lax641446.HistoryVariation.sizeAt k l (pre++s::post) pre.length=endSize k l pre ∧
    Lax641446.HistoryVariation.sizeAt k l (pre++s::post) (pre.length+1)=nextSize k (endSize k l pre) s := by
  induction pre generalizing l with
  | nil => cases post <;> exact ⟨rfl,rfl⟩
  | cons a pre ih => exact ih (nextSize k l a)

private theorem prefix_cells {l : ℕ} (o : Names b l) (pre : List Stage) (s : Stage) (post : List Stage)
    (x : World M k l (pre++s::post)) (w : Assignment b) :
    let y := Lax641446.HistorySplit.split l pre (s::post) x
    let old := ending o pre y.1
    (cell (Lax641446.HistoryVariation.levelNames o (pre++s::post) pre.length x) w).val=(cell old w).val ∧
    (cell (Lax641446.HistoryVariation.levelNames o (pre++s::post) (pre.length+1) x) w).val=(cell (nextNames old y.2.1) w).val := by
  induction pre generalizing l with
  | nil => cases post <;> exact ⟨rfl,rfl⟩
  | cons a pre ih => exact ih (nextNames o x.1) x.2

private theorem frame (H : Plan U k) (j : Fin U.stages) : Frame H j := by
  have seq : H.choices.reverse=before H j++choice H j::afterStage H j := by
    simp only [before,choice,afterStage,List.getElem_cons_drop,List.take_append_drop]
  have split : H.history=pre H j++stage H j::post H j := by
    change H.choices.reverse.map live=_
    conv_lhs => rw [seq,List.map_append,List.map_cons]
  have time : (pre H j).length=j.val := by
    simp only [pre,before,List.length_map,List.length_take,List.length_reverse,H.length,Nat.min_eq_left j.isLt.le]
  have sz := prefix_size k 0 (pre H j) (stage H j) (post H j)
  rw [←split,time] at sz
  have fits := (Lax641446Proofs.FundedHistory.at_stage H _ _ _ seq).fits
  refine ⟨split,time,?_,?_,?_⟩
  · unfold count
    rw [sz.2]
    have pos : 0<2^(nextSize k (endSize k 0 (pre H j)) (stage H j)) := Nat.pow_pos (by decide)
    omega
  · exact congrArg (fun n => 2^n-1+1) sz.1.symm
  · change (choice H j).batch≤(choice H j).slots/2
    omega

private theorem local_cells (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post) (z : WorldPair M k js) (w : Assignment b) :
    (parentIndex k pre s (refined js pre s post eq z w)).val=(label js pre.length z w).val ∧
    (refined js pre s post eq z w).val=(label js (pre.length+1) z w).val := by
  subst js
  let y := Lax641446.HistorySplit.split 0 pre (s::post) z.1.2
  let o := ending Fin.elim0 pre y.1
  have a := prefix_cells Fin.elim0 pre s post z.1.2 w
  have r := (Lax641446Proofs.ScoreCells.refinement o (fun i => questions (y.2.1 i)) w).1
  exact ⟨(congrArg Fin.val r).trans a.1.symm,a.2.symm⟩

private theorem cast_average {js : List Stage} {m n t u : ℕ} (e : m=n) (et : t=u) (ξ : ℕ → ℝ)
    (B C : WorldPair M k js → Score b) (same : B=C)
    (a : WorldPair M k js → Assignment b → Fin m) (c : WorldPair M k js → Assignment b → Fin n)
    (index : ∀ z w, (a z w).val=(c z w).val) (h : Score b → Bool) (x : Lax641446.FrozenScoreExperiment.Sample M k 0 js) (i : Fin m) :
    average ξ t B a h x i=average ξ u C c h x (i.cast e) := by
  subst n u C
  obtain rfl : a=c := funext fun z => funext fun w => Fin.ext (index z w)
  rfl

private theorem cast_norm {m n a b : ℕ} (ef : m=n) (eo : a=b) (π : Fin m → Fin a)
    (f : Fin m → ℝ) (p : Fin a → ℝ) (F : Fin n → ℝ) (P : Fin b → ℝ)
    (fine : ∀ i, f i=F (i.cast ef)) (old : ∀ i, p i=P (i.cast eo)) :
    normOne (fun i => group π f i-p i)=
      normOne (fun i => group (fun u : Fin n => (π (u.cast ef.symm)).cast eo) F i-P i) := by
  subst n b
  obtain rfl : f=F := funext fine
  obtain rfl : p=P := funext old
  rfl

private theorem cost (H : Plan U k) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h) (ν : ℝ)
    (j : Fin U.stages) (d : Frame H j) (drop : Bool)
    (paid : Lax641446.StageComparisons.controls H P (before H j) (choice H j) (afterStage H j) (some (.inl drop)) h ν) :
    let K := vector (M:=M) H h
    let p := if drop then d.deleted (M:=M) h else K j
    let e := fun x => normOne (fun i => group d.parent (K (j+1) x) i-p x i)
    let μ := Lax641446.FrozenScoreExperiment.law P 0 H.history
    Integrable e μ ∧ (∫ x, e x ∂μ)≤ν/U.stages := by
  obtain ⟨eq,small,bd⟩ := paid
  let j₀ := (pre H j).length
  let c := refined (M:=M) (k:=k) H.history (pre H j) (stage H j) (post H j) eq
  let π := parentIndex k (pre H j) (stage H j)
  let erase := if drop then some (Lax641446.ProjectionBudget.subbatch (choice H j) small) else none
  let B := coarse (M:=M) (k:=k) H.history (pre H j) (stage H j) (post H j) eq erase
  let F := average H.radius (j₀+1) (base H.history (j₀+1) (j₀+1)) c h
  let G := average H.radius j₀ B (fun z w => π (c z w)) h
  let K := vector (M:=M) H h
  let p := if drop then d.deleted (M:=M) h else K j
  have comp := Lax641446Proofs.HistoryGradients.comparison H P (pre H j) (stage H j) (post H j) eq erase h mh
  let μ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let err := fun x => normOne (fun i => group π (F x) i-G x i)
  have bnd : Integrable err μ ∧ (∫ x, err x ∂μ)≤ν/U.stages := by
    refine ⟨comp.1,comp.2.trans ?_⟩
    simpa only [pre,List.length_map] using bd
  have rows := local_cells (M:=M) (k:=k) H.history (pre H j) (stage H j) (post H j) eq
  have time : j₀=j.val := d.time
  have ft := congrArg (·+1) time
  have fine (x) (u) : F x u=K (j+1) x (u.cast d.fine) := by
    apply cast_average d.fine ft
    · rw [ft]
    · exact fun z w => (rows z w).2.trans (by rw [ft])
  have old (x) (i) : G x i=p x (i.cast d.old) := by
    cases drop with
    | false =>
      apply cast_average d.old time
      · change base H.history j₀ j₀=base H.history j.val j.val
        rw [time]
      · exact fun z w => (rows z w).1.trans (by rw [d.time])
    | true =>
      change average H.radius j₀ B (fun z w => π (c z w)) h x i = average H.radius j.val B (fun z w => π (c z w)) h x ((i.cast d.old).cast d.old.symm)
      rw [time]
      rfl
  have agree (x) : err x=normOne (fun i => group d.parent (K (j+1) x) i-p x i) :=
    cast_norm d.fine d.old π (F x) (G x) (K (j+1) x) (p x) (fine x) (old x)
  rw [funext agree] at bnd
  exact bnd

theorem deleted_regular (H : Plan U k) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h)
    (j : Fin U.stages) (d : Frame H j) (i : Fin (count k H.history j)) : Regular (fun x => d.deleted (M:=M) h x i) := by
  let η := noiseLaw k 0 H.history H.radius
  have pos (t) := ((Lax641446Proofs.FundedHistory.stages H).2.2.2 t).1
  have pη : IsProbabilityMeasure η := (Lax641446Proofs.HistoryNoise.support (M:=M) k 0 H.history H.radius pos).1
  let π := parentIndex k (pre H j) (stage H j)
  have mc := Lax641446Proofs.HistoryProjection.facts H P (pre H j) (stage H j) (post H j) d.split
    (some (Lax641446.ProjectionBudget.subbatch (choice H j) d.fits)) (le_refl _)
  let B := coarse (M:=M) (k:=k) H.history (pre H j) (stage H j) (post H j) d.split (some (Lax641446.ProjectionBudget.subbatch (choice H j) d.fits))
  let c := refined (M:=M) (k:=k) H.history (pre H j) (stage H j) (post H j) d.split
  let G := Lax641446.HistoryGradients.lookup B (fun z w => π (c z w)) h
  apply Lax641446Proofs.HistoryGradients.average_regular η (F:=Lax641446.GradientAverages.atZero (H.radius j) (i.cast d.old.symm) G)
  apply Lax641446Proofs.HistoryGradients.derivative_regular (H.radius j) (pos j) (i.cast d.old.symm) G
  · exact Lax641446Proofs.HistoryGradients.lookup_m _ _ _ mc.1 (fun w => (measurable_of_finite π).comp (mc.2.1 w)) mh
  · intro z
    change |Lax641446.FiniteWeights.indicator _|≤1
    cases h _ <;> norm_num [Lax641446.FiniteWeights.indicator]

theorem defect_regular {X : Type} [MeasurableSpace X] {m n : ℕ}
    (π : Fin m → Fin n) (f : X → Fin m → ℝ) (g : X → Fin n → ℝ)
    (rf : ∀ u, Regular (fun x => f x u)) (mg : ∀ i, Measurable (fun x => g x i)) :
    Regular (fun x => Lax641446.ScoreStageOrientation.defect π (f x) (g x)) := by
  classical
  apply Lax641446Proofs.ScoreMarginals.reg_sum
  intro u _
  let s := fun x => direction (g x (π u))
  have ms : Measurable s := Measurable.ite (measurableSet_le measurable_const (mg _)) measurable_const measurable_const
  have h₁ (x) : |s x|=1 := by unfold s direction; split <;> norm_num
  obtain ⟨C,bd⟩ := (rf u).2
  have term : Regular (fun x => s x*f x u) :=
    ⟨ms.mul (rf u).1,C,fun x => by rw [abs_mul,h₁,one_mul]; exact bd x⟩
  have absolute : Regular (fun x => |f x u|) :=
    ⟨continuous_abs.measurable.comp (rf u).1,C,fun x => (abs_abs _).le.trans (bd x)⟩
  exact absolute.sub term

theorem defect_int {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {m n : ℕ}
    (π : Fin m → Fin n) (f : X → Fin m → ℝ) (g : X → Fin n → ℝ)
    (rf : ∀ u, Regular (fun x => f x u)) (mg : ∀ i, Measurable (fun x => g x i)) :
    Integrable (fun x => Lax641446.ScoreStageOrientation.defect π (f x) (g x)) μ :=
  (defect_regular π f g rf mg).integrable μ

/--
---
conclusion: Lax641446.GradientChain.orientation
---
Read the actual preceding and updated cell labels from the split
history at each scheduled stage. After renumbering, their two local
gradients are the adjacent coordinates of the same vector sequence.
The deleted comparison uses the actual tested subbatch. Sum both
funded bounds and the terminal variation bound using the orientation
inequality on the shared histories.
-/
theorem orientation {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (low : Estimates Z.plan (Z.tests F) h ν) :
    let H := Z.plan
    let μ := Lax641446.FrozenScoreExperiment.law (Z.tests F).sampler 0 H.history
    let K := vector (M:=(Z.tests F).M) H h
    ∃ d : ∀ j, Frame H j,
      (∫ x, normOne (K Z.calibration.stages x) ∂μ)≤Lax641446.FormulaSchedule.T q*ν ∧
      (∀ (j : Fin Z.calibration.stages) (p : Lax641446.FrozenScoreExperiment.Sample (Z.tests F).M Z.calibration.common.queries 0 H.history → Fin (count _ H.history j) → ℝ),
        p=K j ∨ p=(d j).deleted (M:=(Z.tests F).M) h →
        let e := fun x => normOne (fun i => group (d j).parent (K (j+1) x) i-p x i)
        Integrable e μ ∧ (∫ x, e x ∂μ)≤ν/Z.calibration.stages) ∧
      (∑ j : Fin Z.calibration.stages, ∫ x, Lax641446.ScoreStageOrientation.defect (d j).parent (K (j+1) x) ((d j).deleted (M:=(Z.tests F).M) h x) ∂μ)
        ≤(Lax641446.FormulaSchedule.T q+3)*ν := by
  let H := Z.plan
  let P := (Z.tests F).sampler
  let μ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let K := vector (M:=(Z.tests F).M) H h
  let d := frame H
  let N := Z.calibration.stages
  have pμ : IsProbabilityMeasure μ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  have rg (t) (u) := vector_regular H P h mh t u
  have reg (t) : Integrable (fun x => normOne (K t x)) μ := integrable_finsetSum _ fun u _ => ((rg t u).integrable μ).abs
  have stageCost (j : Fin N) (p : Lax641446.FrozenScoreExperiment.Sample (Z.tests F).M Z.calibration.common.queries 0 H.history → Fin (count _ H.history j) → ℝ)
      (alt : p=K j ∨ p=(d j).deleted (M:=(Z.tests F).M) h) :
      let e := fun x => normOne (fun i => group (d j).parent (K (j+1) x) i-p x i)
      Integrable e μ ∧ (∫ x, e x ∂μ)≤ν/N := by
    rcases alt with rfl | rfl
    · exact cost H P h mh ν j (d j) false (low.stage j (some (.inl false)))
    · exact cost H P h mh ν j (d j) true (low.stage j (some (.inl true)))
  have last : (∫ x, normOne (K N x) ∂μ)≤Lax641446.FormulaSchedule.T q*ν := by
    have v := marked H P h mh (N-1) (fun _ => Set.univ)
    simp only [Set.preimage_univ,Measure.restrict_univ] at v
    have bd := v.trans low.finalVariation
    have t : N-1+1=N := Nat.sub_add_cancel (show 1≤N from Z.calibration.stages_pos)
    rw [t] at bd
    change (∫ x, ∑ i, |K N x i| ∂μ)≤_
    rw [integral_finsetSum _ (fun i _ => ((rg N i).integrable μ).abs)]
    exact bd
  refine ⟨d,last,stageCost,?_⟩
  exact Lax641446Proofs.ScoreStageOrientation.telescope μ (fun i : Fin (N+1) => count _ H.history i.val)
    (fun j => (d j).parent) (fun t => K t.val) (fun j => (d j).deleted (M:=(Z.tests F).M) h)
    _ ν (fun i => reg i.val) (fun j => defect_int μ (d j).parent _ _ (rg (j.val+1)) (fun i => (deleted_regular H P h mh j (d j) i).1))
    last stageCost Z.calibration.stages_pos

end
end Lax641446Proofs.GradientChain
