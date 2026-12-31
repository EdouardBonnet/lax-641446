import Lax641446.SharedSlotPath
import Lax641446Proofs.HistoryPath
import Lax641446Proofs.ForcedProjections

namespace Lax641446Proofs.SharedSlotPath
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.HistoryNoise
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.ScoreCells
open Lax641446.ForcedProjections Lax641446.FiniteWeights Lax641446.GradientChain Lax641446.SharedSlotPath
open Lax641446.ScoreKeys Lax641446.HistoryAmplitudes
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

private theorem answer_same {l : ℕ} (old : Names b l) (s : Stage) (x : Batch M k l s) (i : Fin s.count)
    (w v : Assignment b) (same : cell (nextNames old x) w=cell (nextNames old x) v) :
    (x i).1.1.eval w=(x i).1.1.eval v := by
  have aw := (Lax641446.ScoreCells.refinement old (fun j => questions (x j)) w).2 i 0
  have av := (Lax641446.ScoreCells.refinement old (fun j => questions (x j)) v).2 i 0
  exact congrArg (x i).1.1.test (aw.symm.trans ((congrArg (fun z => answers z i 0) same).trans av))

private theorem reads {l : ℕ} (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count)
    (x : World M k l (pre++s::post)) (w v : Assignment b)
    (same : (cell (Lax641446.HistoryVariation.levelNames old (pre++s::post) (pre.length+1) x) w).val=
      (cell (Lax641446.HistoryVariation.levelNames old (pre++s::post) (pre.length+1) x) v).val) :
    (Lax641446.HistoryMarks.pick l pre s post x i).1.1.eval w=(Lax641446.HistoryMarks.pick l pre s post x i).1.1.eval v := by
  induction pre generalizing l with
  | nil => cases post <;> exact answer_same old s x.1 i w v (Fin.ext same)
  | cons q pre ih => exact ih (nextNames old x.1) x.2 same

private theorem at_level (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post) (i : Fin s.count)
    (x : Lax641446.FrozenScoreExperiment.Sample M k 0 js) (w v : Assignment b)
    (same : Lax641446.HistoryPath.address js (pre.length+1) x w=Lax641446.HistoryPath.address js (pre.length+1) x v) :
    (Lax641446.HistoryMarks.pick 0 pre s post (eq ▸ x.2) i).1.1.eval w=(Lax641446.HistoryMarks.pick 0 pre s post (eq ▸ x.2) i).1.1.eval v := by
  subst js
  exact reads Fin.elim0 pre s post i x.2 w v (congrArg (fun u : Fin (count k (pre++s::post) (pre.length+1)) => u.val) same)

/--
---
conclusion: Lax641446.SharedSlotPath.cells
---
The refined partition records the primary questions of the selected
slot. Assignments in the same cell give the same answers to those
questions, hence the same predicate value. An assignment witnessing
a positive cell therefore certifies the value at every assignment
in the cell.
-/
theorem cells (D : Test H M) (i : Fin D.count) (x : History H M) (w : Assignment b) :
    hit D i x (Lax641446.HistoryPath.address H.history (D.pre.length+1) x w)=(sample D i x).1.1.eval w := by
  apply Bool.eq_iff_iff.mpr
  simp only [hit,decide_eq_true_eq]
  constructor
  · rintro ⟨v,same,yes⟩
    exact (at_level H.history D.pre D.stage D.post D.split (D.slot i) x v w same).symm.trans yes
  · exact fun yes => ⟨w,rfl,yes⟩

private theorem names {l : ℕ} (o : Names b l) (s : Stage) (x : Batch M k l s) (i : Fin s.count) (a : ℝ) :
    nextNames o (insertTrial s x i (x i).1.1 a (x i).2)=nextNames o x := by
  apply congrArg (refine o)
  funext j
  by_cases eq : j=i
  · subst j; simp [insertTrial,questions]
  · simp [insertTrial,eq]

private theorem geometry {l : ℕ} (o : Names b l) (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count)
    (x : World M k l (pre++s::post)) (a : ℝ) (t : ℕ) :
    let js := pre++s::post
    let y := retune l pre s post i a x
    Lax641446.HistoryVariation.levelNames o js t y=Lax641446.HistoryVariation.levelNames o js t x ∧
      ∀ r, shift o js t y r=shift o js t x r := by
  induction pre generalizing l t with
  | nil =>
    cases t with
    | zero => exact ⟨rfl,fun _ => rfl⟩
    | succ t =>
      have same := names o s x.1 i a
      exact ⟨congrArg (fun p => Lax641446.HistoryVariation.levelNames p post t x.2) same,fun r => by
        funext w
        exact congrArg (fun p => r.1 (cell o w)+shift p post t x.2 r.2 w) same⟩
  | cons q pre ih =>
    cases t with
    | zero => exact ⟨rfl,fun _ => rfl⟩
    | succ t =>
      obtain ⟨names,pres⟩ := ih (nextNames o x.1) x.2 t
      exact ⟨names,fun r => funext fun w => congrArg (r.1 (cell o w)+·) (congrFun (pres r.2) w)⟩

private theorem batch_change {l : ℕ} (o : Names b l) (s : Stage) (x : Batch M k l s) (i : Fin s.count)
    (shared : (x i).2.1=none) (a : ℝ) (w : Assignment b) :
    actual o s (insertTrial s x i (x i).1.1 a (x i).2) w-actual o s x w =
      s.scale*(a-(x i).1.2)*indicator ((x i).1.1.eval w) := by
  let y := insertTrial s x i (x i).1.1 a (x i).2
  have sum : (∑ j, (trialScore o (y j) w-trialScore o (x j) w))=(a-(x i).1.2)*indicator ((x i).1.1.eval w) := by
    rw [Finset.sum_eq_single i]
    · simp only [y,insertTrial,Function.update_self,trialScore,decode,Lax641446.ScorePathMenu.update,shared]
      ring
    · intro j _ ne
      simp [y,insertTrial,ne]
    · simp
  change s.scale*(∑ j, trialScore o (y j) w)-s.scale*(∑ j, trialScore o (x j) w)=_
  rw [←mul_sub,←Finset.sum_sub_distrib,sum,mul_assoc]

private theorem score_delta {l : ℕ} (o : Names b l) (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count)
    (x : World M k l (pre++s::post)) (shared : (Lax641446.HistoryMarks.pick l pre s post x i).2.1=none) (a : ℝ) (w : Assignment b) :
    let js := pre++s::post
    let p := Lax641446.HistoryMarks.pick l pre s post x i
    after o js (pre.length+1) (retune l pre s post i a x) w=after o js (pre.length+1) x w+
      s.scale*(a-p.1.2)*indicator (p.1.1.eval w) := by
  induction pre generalizing l with
  | nil =>
    let y := insertTrial s x.1 i (x.1 i).1.1 a (x.1 i).2
    have change := batch_change o s x.1 i shared a w
    have same := names o s x.1 i a
    change actual o s y w+after (nextNames o y) post 0 x.2 w=
      actual o s x.1 w+after (nextNames o x.1) post 0 x.2 w+s.scale*(a-(x.1 i).1.2)*indicator ((x.1 i).1.1.eval w)
    rw [show nextNames o y=nextNames o x.1 from same]
    change actual o s y w-actual o s x.1 w=_ at change
    linarith
  | cons q pre ih =>
    have eq := ih (nextNames o x.1) x.2 shared
    dsimp only
    change actual o q x.1 w+after (nextNames o x.1) (pre++s::post) (pre.length+1) (retune _ pre s post i a x.2) w=_
    rw [eq]
    exact (add_assoc ..).symm

private theorem paired (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post) (i : Fin s.count)
    (x : Lax641446.FrozenScoreExperiment.Sample M k 0 js) (shared : (Lax641446.HistoryMarks.pick 0 pre s post (eq ▸ x.2) i).2.1=none) (a : ℝ) :
    let p := Lax641446.HistoryMarks.pick 0 pre s post (eq ▸ x.2) i
    let t := pre.length+1
    let y : Lax641446.FrozenScoreExperiment.Sample M k 0 js := (x.1,eq.symm ▸ retune 0 pre s post i a (eq ▸ x.2))
    (∀ w, Lax641446.FrozenScoreExperiment.score Fin.elim0 js t y w=Lax641446.FrozenScoreExperiment.score Fin.elim0 js t x w+s.scale*(a-p.1.2)*indicator (p.1.1.eval w)) ∧
    (∀ r l, shift Fin.elim0 js l y.2 r=shift Fin.elim0 js l x.2 r) ∧
    (∀ w, Lax641446.HistoryPath.address js t y w=Lax641446.HistoryPath.address js t x w) := by
  subst js
  have g := geometry Fin.elim0 pre s post i x.2 a
  refine ⟨fun w => ?_,fun r l => (g l).2 r,fun w => congrArg (fun o => Lax641446.GradientChain.normalize _ (cell o w)) (g _).1⟩
  have eq := score_delta Fin.elim0 pre s post i x.2 shared a w
  change start 0 _ x.1 w+after Fin.elim0 _ (pre.length+1) (retune 0 pre s post i a x.2) w=_
  rw [eq]
  exact (add_assoc ..).symm

/--
---
conclusion: Lax641446.SharedSlotPath.change
---
Changing the shared primary amplitude alters its summand by its
scaled increment times the primary predicate. The remaining summands
are fixed. None of the query lists changes, so every preceding noise
coordinate and the fine cell of every assignment stay fixed as well.
-/
theorem change (D : Test H M) (i : Fin D.count) (x : History H M) (shared : (sample D i x).2.1=none)
    (a : ℝ) :
    let js := H.history
    let t := D.pre.length+1
    let y := curve D i x a
    (∀ w, Lax641446.FrozenScoreExperiment.score Fin.elim0 js t y w=Lax641446.FrozenScoreExperiment.score Fin.elim0 js t x w+
      D.stage.scale*(a-(sample D i x).1.2)*indicator ((sample D i x).1.1.eval w)) ∧
    (∀ r l, shift Fin.elim0 js l y.2 r=shift Fin.elim0 js l x.2 r) ∧
    (∀ w, Lax641446.HistoryPath.address js t y w=Lax641446.HistoryPath.address js t x w) :=
  paired H.history D.pre D.stage D.post D.split (D.slot i) x shared a

/--
---
conclusion: Lax641446.SharedSlotPath.derivative
---
Center the shared amplitude path at the requested amplitude. Its
increment is the scale times the cell predicate, with the same
partition and the same noise for every amplitude. Apply the
full-history directional derivative at the centered history and
translate the real parameter back to its original value.
-/
theorem derivative (D : Test H M) (i : Fin D.count) (x : History H M) (shared : (sample D i x).2.1=none)
    (h : Score b → Bool) (mh : Measurable h) (a : ℝ) :
    let t := D.pre.length+1
    HasDerivAt (fun u : ℝ => Lax641446.AdjacentNoise.average H D.pre.length t h (curve D i x u))
      (D.stage.scale*∑ z, indicator (hit D i x z)*vector (M:=M) H h t (curve D i x a) z) a := by
  let js := H.history
  let t := D.pre.length+1
  let y := curve D i x a
  let B := Lax641446.FrozenScoreExperiment.score Fin.elim0 js t y
  let f (u : ℝ) := Lax641446.AdjacentNoise.average H D.pre.length t h (curve D i x u)
  let d := fun z => D.stage.scale*indicator (hit D i x z)
  have valid : t≤js.length := by change D.pre.length+1≤H.history.length; rw [D.split,List.length_append,List.length_cons]; omega
  have du := Lax641446.HistoryPath.derivative H t valid h mh y d
  have ca := Lax641446.SharedSlotPath.change D i x shared a
  have eq (v : ℝ) : f (a+v)=Lax641446.HistoryPath.value js H.radius t y B h (v • d) := by
    have cv := Lax641446.SharedSlotPath.change D i x shared (a+v)
    apply integral_congr_ae
    filter_upwards with r
    apply congrArg (fun s : Score b => indicator (h s))
    funext w
    change Lax641446.FrozenScoreExperiment.score Fin.elim0 js t (curve D i x (a+v)) w+shift Fin.elim0 js t (curve D i x (a+v)).2 r w =
      Lax641446.FrozenScoreExperiment.score Fin.elim0 js t (curve D i x a) w+shift Fin.elim0 js t y.2 r w+
        v*(D.stage.scale*indicator (hit D i x (Lax641446.HistoryPath.address js t y w)))
    rw [cv.1 w,ca.1 w,cv.2.1 r t,ca.2.1 r t,ca.2.2 w,Lax641446.SharedSlotPath.cells]
    ring
  have coef : (∑ i', d i'*vector (M:=M) H h t y i')=D.stage.scale*∑ z, indicator (hit D i x z)*vector (M:=M) H h t y z := by
    simp only [d,mul_assoc,Finset.mul_sum]
  rw [coef,←funext eq] at du
  let slope := D.stage.scale*∑ z, indicator (hit D i x z)*vector (M:=M) H h t y z
  have centered : HasDerivAt (fun v => f (a+v)) slope (a-a) := by simpa only [sub_self] using du
  have comp := centered.comp (h:=fun u => u-a) a ((hasDerivAt_id a).sub_const a)
  change HasDerivAt (fun u => f (a+(u-a))) (slope*1) a at comp
  simpa only [show ∀ u : ℝ, a+(u-a)=u by intro u; ring,mul_one] using comp

end
end Lax641446Proofs.SharedSlotPath
