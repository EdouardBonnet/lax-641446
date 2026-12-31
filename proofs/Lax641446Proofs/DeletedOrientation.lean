import Lax641446.DeletedOrientation
import Lax641446Proofs.ExteriorCoordinates
import Lax641446Proofs.GradientChain

namespace Lax641446Proofs.DeletedOrientation
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.GradientChain Lax641446.ScoreKeys Lax641446.HistoryNoise
open Lax641446.HistoryProjection Lax641446.ExteriorCoordinates Lax641446.RedrawnSlot Lax641446.FormulaComparisons
open Lax641446.DeletedOrientation Lax641446.ScoreCells
noncomputable section
open scoped Classical
variable {b k l : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k} {j : Fin U.stages}

private theorem early (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count)
    (t : Sample M k (2^(endSize k l pre))) (x : World M k l (pre++s::post)) (r : Noise k l (pre++s::post))
    (a : ℕ) (ha : a≤pre.length) : shift old (pre++s::post) a (install l pre s post i t x) r=shift old (pre++s::post) a x r := by
  induction pre generalizing l a with
  | nil => cases a with
    | zero => rfl
    | succ a => simp at ha
  | cons q pre ih =>
    cases a with
    | zero => rfl
    | succ a =>
      have e := ih (nextNames old x.1) t x.2 r.2 a (Nat.le_of_succ_le_succ ha)
      exact funext fun w => congrArg (r.1 (cell old w)+·) (congrFun e w)

private theorem cancelled (old : Names b l) (s : Stage) (E : Finset (Fin s.count)) (i : Fin s.count) (hi : i∈E)
    (t : Sample M k (2^l)) (x : Batch M k l s) (w : Assignment b) :
    actual old s (Function.update x i t) w-selected old s true E (Function.update x i t) w=
      actual old s x w-selected old s true E x w := by
  have rest (y : Batch M k l s) : actual old s y w-selected old s true E y w =
      s.scale*(∑ j ∈ Eᶜ, trialScore old (y j) w) := by
    change s.scale*(∑ j, trialScore old (y j) w)-s.scale*(∑ j ∈ E, trialScore old (y j) w)=_
    rw [←mul_sub,←Finset.sum_add_sum_compl E (fun j => trialScore old (y j) w),add_sub_cancel_left]
  rw [rest,rest]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    have ne : j≠i := fun e => (Finset.mem_compl.mp hj) (e ▸ hi)
    rw [Function.update_of_ne ne]

private theorem expanded (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage) (x : World M k l (pre++s::post)) :
    let z := Lax641446.HistorySplit.split l pre (s::post) x
    after old (pre++s::post) (pre.length+1) x=
      after old pre pre.length z.1+actual (ending old pre z.1) s z.2.1+start _ post z.2.2 := by
  let z := Lax641446.HistorySplit.split l pre (s::post) x
  let o := ending old pre z.1
  have zero : after (nextNames o z.2.1) post 0 z.2.2=start _ post z.2.2 := by cases post <;> rfl
  have step : after o (s::post) 1 z.2=actual o s z.2.1+start _ post z.2.2 := congrArg (actual o s z.2.1+·) zero
  rw [Lax641446.HistorySplit.score old pre (s::post) 1 x,step]
  exact (add_assoc ..).symm

/--
---
conclusion: Lax641446.DeletedOrientation.erased
---
Separate the prefix, current batch and suffix. The contribution of each
erased slot cancels from the score after its processed contribution is
subtracted. All prefix noises survive the replacement. Projecting the
new fine cell to its parent reads just the same prefix answers.
-/
theorem erased (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    (E : Finset (Fin s.count)) (i : Fin s.count) (hi : i∈E)
    (t : Sample M k (2^(endSize k 0 pre))) (x : Lax641446.AdjacentNoise.History M k js) (r : Noise k 0 js) :
    let y := replace js pre s post eq i t x
    coarse js pre s post eq (some E) (y,r)=coarse js pre s post eq (some E) (x,r) ∧
      ∀ w, parentIndex k pre s (refined js pre s post eq (y,r) w)=parentIndex k pre s (refined js pre s post eq (x,r) w) := by
  subst js
  let js := pre++s::post
  let y := install 0 pre s post i t x.2
  let z := Lax641446.HistorySplit.split 0 pre (s::post) x.2
  let a : Lax641446.AdjacentNoise.History M k js := (x.1,y)
  let o := ending Fin.elim0 pre z.1
  have sp : Lax641446.HistorySplit.split 0 pre (s::post) y=(z.1,Function.update z.2.1 i t,z.2.2) :=
    Lax641446Proofs.ExteriorCoordinates.split_install 0 pre s post i t x.2
  have ext : extract js pre s post rfl (a,r)=(o,Function.update z.2.1 i t) := by
    change (ending Fin.elim0 pre (Lax641446.HistorySplit.split 0 pre (s::post) y).1,(Lax641446.HistorySplit.split 0 pre (s::post) y).2.1)=_
    rw [sp]
  have orig : extract js pre s post rfl (x,r)=(o,z.2.1) := rfl
  have noise : prefixShift js pre.length (a,r)=prefixShift js pre.length (x,r) := by
    cases v : pre.length with
    | zero => rfl
    | succ n => exact early Fin.elim0 pre s post i t x.2 r n (by omega)
  constructor
  · change start 0 js x.1+after Fin.elim0 js (pre.length+1) y+prefixShift js pre.length (a,r)-
      selected (extract js pre s post rfl (a,r)).1 s true E (extract js pre s post rfl (a,r)).2=_
    change _=start 0 js x.1+after Fin.elim0 js (pre.length+1) x.2+prefixShift js pre.length (x,r)-
      selected (extract js pre s post rfl (x,r)).1 s true E (extract js pre s post rfl (x,r)).2
    rw [ext,orig,noise,expanded Fin.elim0 pre s post y,expanded Fin.elim0 pre s post x.2,sp]
    funext w
    have c := cancelled o s E i hi t z.2.1 w
    let A := start 0 js x.1 w
    let B := after Fin.elim0 pre pre.length z.1 w
    let C := start (nextSize k (endSize k 0 pre) s) post z.2.2 w
    let N := prefixShift js pre.length (x,r) w
    change A+(B+actual o s (Function.update z.2.1 i t) w+C)+N-selected o s true E (Function.update z.2.1 i t) w=
      A+(B+actual o s z.2.1 w+C)+N-selected o s true E z.2.1 w
    linarith only [c]
  · intro w
    change parentIndex k pre s (cell (nextNames (extract js pre s post rfl (a,r)).1 (extract js pre s post rfl (a,r)).2) w)=
      parentIndex k pre s (cell (nextNames (extract js pre s post rfl (x,r)).1 (extract js pre s post rfl (x,r)).2) w)
    rw [ext,orig]
    apply Fin.ext
    exact (congrArg Fin.val (Lax641446.ScoreCells.refinement o (fun j => questions (Function.update z.2.1 i t j)) w).1).trans
      (congrArg Fin.val (Lax641446.ScoreCells.refinement o (fun j => questions (z.2.1 j)) w).1).symm

theorem update_eq (l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage)
    (i : Fin s.count) (z : Lax641446.PresentedForcing.Trial M k (2^(endSize k l pre))) (x : World M k l (pre++s::post)) :
    Lax641446.ForcedHistory.changeTrial l pre s post i z x=
      install l pre s post i ((Lax641446.HistoryMarks.pick l pre s post x i).1,z) x := by
  induction pre generalizing l with
  | nil => rfl
  | cons q pre ih => exact congrArg (x.1,·) (ih _ z x.2)

/--
---
conclusion: Lax641446.DeletedOrientation.stable
---
The deleted gradient averages the derivative of the lookup of the
erased score on the parent partition. Both ingredients are unchanged
at every draw of the smoothing noise. The gradient and every sign
therefore survive an arbitrary trial redraw in the tested subbatch.
Each sign is a measurable threshold of the deleted gradient.
-/
theorem stable (d : Frame H j) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h) :
    Measurable (descriptor d h (M:=M)) ∧ ∀ (i : Fin (choice H j).batch) (x : History H M)
      (z : Lax641446.PresentedForcing.Trial M k (2^(endSize k 0 (pre H j)))),
      let y := change (pre H j) (stage H j) (post H j) d.split (i.castLE d.fits) x z
      d.deleted (M:=M) h y=d.deleted (M:=M) h x ∧ descriptor d h y=descriptor d h x := by
  constructor
  · apply measurable_pi_lambda
    intro i
    let q := (normalize _ i).cast d.old
    have m := (Lax641446Proofs.GradientChain.deleted_regular H P h mh j d q).1
    have eq : (fun x => descriptor d h (M:=M) x i)=(fun x => if 0≤d.deleted (M:=M) h x q then true else false) :=
      funext fun x => by by_cases ok : 0≤d.deleted (M:=M) h x q <;> simp only [descriptor,q] at ok ⊢ <;> simp [ok]
    rw [eq]
    exact Measurable.ite (measurableSet_le measurable_const m) measurable_const measurable_const
  · intro i x z
    let a := pre H j
    let s := stage H j
    let b' := post H j
    let idx := i.castLE d.fits
    let E := Lax641446.ProjectionBudget.subbatch (choice H j) d.fits
    let y := change a s b' d.split idx x z
    let sample := Lax641446.HistoryMarks.pick 0 a s b' (d.split ▸ x.2) idx
    have same : y=replace H.history a s b' d.split idx (sample.1,z) x :=
      congrArg (fun u => ((x.1,d.split.symm ▸ u) : History H M))
        (update_eq 0 a s b' idx z (d.split ▸ x.2))
    have mem : idx∈E := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have eq : d.deleted (M:=M) h y=d.deleted (M:=M) h x := by
      funext c
      apply integral_congr_ae
      filter_upwards with r
      let n := 2^(endSize k 0 a)-1+1
      apply congrArg (fun f : Lax641446.CellSmoothing.Vec n → ℝ =>
        Lax641446.CellSmoothing.gradient (H.radius j) f 0 (c.cast d.old.symm))
      funext v
      apply congrArg (fun B : Score _ => Lax641446.FiniteWeights.indicator (h B))
      funext w
      change coarse H.history a s b' d.split (some E) (y,r) w+v (parentIndex k a s (refined H.history a s b' d.split (y,r) w))=_
      rw [same]
      have keep := Lax641446.DeletedOrientation.erased H.history a s b' d.split E idx mem (sample.1,z) x r
      rw [keep.1,keep.2 w]
    exact ⟨eq,funext fun q => congrArg (fun u : ℝ => decide (0≤u)) (congrFun eq _)⟩

end
end Lax641446Proofs.DeletedOrientation
