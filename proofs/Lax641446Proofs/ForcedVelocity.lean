import Lax641446.ForcedVelocity
import Lax641446Proofs.ForcedPathLaw
import Lax641446Proofs.TimedSlot

namespace Lax641446Proofs.ForcedVelocity
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.GradientChain Lax641446.FormulaComparisons Lax641446.ScorePathMenu
open Lax641446.AdaptiveSlot Lax641446.AdaptiveEndpoints Lax641446.DeletedOrientation Lax641446.ForcedPathLaw
open Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.HistoryMarks Lax641446.TimedSlot Lax641446.ForcedVelocity
open Lax641446.ScoreStageOrientation Lax641446.HistoryProjection
noncomputable section
open scoped Classical
variable {b k l : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k} {j : Fin U.stages}

private theorem overwrite (l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count)
    (z : Lax641446.PresentedForcing.Trial M k (2^(endSize k l pre))) (x : World M k l (pre++s::post)) (u : ℝ) :
    move l pre s post i (Lax641446.ForcedHistory.changeTrial l pre s post i z x) u=
      Lax641446.ForcedHistory.changeTrial l pre s post i (z.1,z.2.1,z.2.2.1,u) x := by
  induction pre generalizing l with
  | nil =>
    simp only [move,pick,atTime,Lax641446.ExteriorCoordinates.install,Lax641446.ForcedHistory.changeTrial,Function.update_self]
    refine Prod.ext ?_ rfl
    funext j
    by_cases e : j=i
    · subst j; simp [Function.update]; rfl
    · exact (Function.update_of_ne e _ _).trans ((Function.update_of_ne e _ _).trans (Function.update_of_ne e _ _).symm)
  | cons q qs ih => exact congrArg (x.1,·) (ih _ z x.2)

private theorem lift_curve (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post) (i : Fin s.count)
    (z : Lax641446.PresentedForcing.Trial M k (2^(endSize k 0 pre))) (x : Lax641446.AdjacentNoise.History M k js) (u : ℝ) :
    let y := Lax641446.RedrawnSlot.change pre s post eq i x z
    (y.1,eq.symm ▸ move 0 pre s post i (eq ▸ y.2) u)=
      Lax641446.RedrawnSlot.change pre s post eq i x (z.1,z.2.1,z.2.2.1,u) := by
  subst js
  exact congrArg (x.1,·) (overwrite 0 pre s post i z x.2 u)

/--
---
conclusion: Lax641446.ForcedVelocity.curve
---
At the distinguished slot both updates keep the primary pair, mode,
orientation, programs and amplitude. The second update overwrites the
old time. All earlier batches and all other slots agree.
-/
theorem curve (D : Test H M) (m : Mode M) (σ : History H M → Descriptor D) (x : Lax641446.ForcedPathLaw.Sample D) (u : ℝ) :
    Lax641446.TimedSlot.curve D x.1.2 (rebuild D m σ x) u=rebuild D m σ (retime D x u) :=
  lift_curve H.history D.pre D.stage D.post D.split (D.slot x.1.2) (some (m,σ x.1.1,true),x.2) x.1.1 u

private theorem at_child (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage) (x : World M k l (pre++s::post)) (w : Assignment b) :
    (cell (Lax641446.HistoryVariation.levelNames old (pre++s::post) (pre.length+1) x) w).val =
      (cell (nextNames (previous old pre s post x) (pick l pre s post x)) w).val := by
  induction pre generalizing l with
  | nil => cases post <;> rfl
  | cons q qs ih => exact ih (nextNames old x.1) x.2

private theorem local_child (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    (x : Lax641446.AdjacentNoise.History M k js) (w : Assignment b) :
    (Lax641446.HistoryPath.address js (pre.length+1) x w).val=
      (cell (nextNames (previous Fin.elim0 pre s post (eq ▸ x.2)) (pick 0 pre s post (eq ▸ x.2))) w).val := by
  subst js
  exact at_child Fin.elim0 pre s post x.2 w

private theorem parent_sign (d : Frame H j) (h : Score b → Bool) (x y : History H M) (w : Assignment b) :
    orientation d h x (Lax641446.HistoryPath.address H.history ((pre H j).length+1) y w)=
      sign (descriptor d h x (cell (previous Fin.elim0 (pre H j) (stage H j) (post H j) (d.split ▸ y.2)) w)) := by
  let o := previous Fin.elim0 (pre H j) (stage H j) (post H j) (d.split ▸ y.2)
  let z := pick 0 (pre H j) (stage H j) (post H j) (d.split ▸ y.2)
  let c := Lax641446.HistoryPath.address H.history ((pre H j).length+1) y w
  have fine : (c.cast (congrArg (fun a => count k H.history (a+1)) d.time)).cast d.fine.symm=cell (nextNames o z) w :=
    Fin.ext (local_child H.history _ _ _ d.split y w)
  have par : d.parent (c.cast (congrArg (fun a => count k H.history (a+1)) d.time))=(normalize _ (cell o w)).cast d.old := by
    unfold Frame.parent
    rw [fine]
    have raw := congrArg Fin.val (Lax641446Proofs.ScoreCells.refinement o (fun i => questions (z i)) w).1
    exact Fin.ext raw
  change direction (d.deleted (M:=M) h x (d.parent _))=sign (decide (0≤d.deleted (M:=M) h x ((normalize _ (cell o w)).cast d.old)))
  rw [par]
  simp [direction,sign]

private def data (v : Fresh b k) : Data b := (Lax641446.PrimitivePrograms.pairEval v.1,v.2)

private theorem jump (old : Names b l) (y : Lax641446.PresentedTrials.Sample M k (2^l))
    (m : Mode M) (σ : Fin (2^l) → Bool) (v : Fresh b k) (eq : y.2=(some (m,σ,true),v)) (w : Assignment b) :
    trialScore old (atTime y 1) w-trialScore old (atTime y 0) w=
      (endpoints M m (σ (cell old w)) (data v) w).2-(endpoints M m (σ (cell old w)) (data v) w).1 := by
  rcases y with ⟨a,y⟩
  change y=_ at eq
  subst y
  rcases m with i|⟨⟨t,e⟩|e⟩
  · simp [trialScore,atTime,decode,update,path,sign,endpoints,data]
  · cases e <;> simp [trialScore,atTime,decode,update,path,sign,endpoints,data]
  · cases e <;> simp [trialScore,atTime,decode,update,path,sign,endpoints,data]

/--
---
conclusion: Lax641446.ForcedVelocity.speed
---
Read the fine cell's parent as the old question cell of any assignment
that occupies it. Its stored descriptor is the deleted-gradient sign.
The program pair has the prescribed semantic law, whose endpoints lie
in the unit interval in absolute value and are ordered after applying
that sign. Their signed difference therefore belongs to [0, 2].
-/
theorem speed (d : Frame H j) (hp : 0<(choice H j).batch) (P : Sampler M k)
    (h : Score b → Bool) (m : Mode M) :
    let D := tested M d hp
    ∀ᵐ x ∂law D P m, ∀ c,
      let y := rebuild D m (descriptor d h) x
      let v := Lax641446.TimedSlot.velocity D x.1.2 y c
      0≤orientation d h x.1.1 c*v ∧ orientation d h x.1.1 c*v≤2 := by
  let D := tested M d hp
  have pb : IsProbabilityMeasure ((Lax641446.FrozenScoreExperiment.law P 0 H.history).prod D.indexLaw) := by
    have pr := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
    have pi : IsProbabilityMeasure D.indexLaw := by unfold Test.indexLaw; infer_instance
    infer_instance
  have hq := Lax641446Proofs.PrimaryPresentations.pmf_map (P.fresh m) Lax641446.PrimitivePrograms.pairEval
  rw [P.fresh_law] at hq
  have mp : MeasurePreserving data (freshLaw P m) (dataLaw M m) := hq.prod (MeasurePreserving.id _)
  have pp : MeasurePreserving (fun x : Lax641446.ForcedPathLaw.Sample D => data x.2) (law D P m) (dataLaw M m) :=
    mp.comp measurePreserving_snd
  filter_upwards [pp.quasiMeasurePreserving.ae (Lax641446Proofs.ScorePathMenu.oriented M m)] with x hx
  intro c
  let i := x.1.2
  let σ := descriptor d h x.1.1
  let y := rebuild D m (descriptor d h) x
  let o := previous Fin.elim0 D.pre D.stage D.post (D.split ▸ y.2)
  let addr := Lax641446.HistoryPath.address H.history (D.pre.length+1) y
  change 0≤orientation d h x.1.1 c*velocity D i y c ∧ orientation d h x.1.1 c*velocity D i y c≤2
  by_cases used : ∃ w, addr w=c
  · obtain ⟨w,rfl⟩ := used
    have tagged : (Lax641446.SharedSlotPath.sample D i y).2=(some (m,σ,true),x.2) :=
      Lax641446Proofs.SharedConditioning.sample_redraw D i _
    have e := jump o _ m σ x.2 tagged w
    have par : orientation d h x.1.1 (addr w)=sign (σ (cell o w)) := parent_sign d h x.1.1 y w
    rw [Lax641446Proofs.TimedSlot.cells,show slope D i y w=_ from e,par]
    obtain ⟨left,right,lower,_⟩ := hx (σ (cell o w)) w
    refine ⟨lower,?_⟩
    have bound := (abs_sub (endpoints M m (σ (cell o w)) (data x.2) w).2 _).trans (add_le_add right left)
    have unit : |sign (σ (cell o w))|=1 := by cases σ (cell o w) <;> norm_num [sign]
    have ab := le_abs_self (sign (σ (cell o w))*((endpoints M m (σ (cell o w)) (data x.2) w).2-(endpoints M m (σ (cell o w)) (data x.2) w).1))
    rw [abs_mul,unit,one_mul] at ab
    exact ab.trans (bound.trans_eq (by norm_num))
  · have zero : velocity D i y c=0 := dif_neg used
    rw [zero,mul_zero]
    norm_num

end
end Lax641446Proofs.ForcedVelocity
