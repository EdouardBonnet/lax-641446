import Lax641446.TimedSlot
import Lax641446Proofs.ExteriorCoordinates
import Lax641446Proofs.SharedSlotPath

namespace Lax641446Proofs.TimedSlot
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.HistoryNoise
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.ScoreCells
open Lax641446.ForcedProjections Lax641446.GradientChain Lax641446.ScorePathMenu
open Lax641446.HistoryMarks Lax641446.ExteriorCoordinates Lax641446.FiniteWeights Lax641446.TimedSlot
open Lax641446.ScoreKeys
noncomputable section
open scoped Classical
variable {b k l : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

private theorem names (o : Names b l) (s : Stage) (x : Batch M k l s) (i : Fin s.count) (u : ℝ) :
    nextNames o (Function.update x i (atTime (x i) u))=nextNames o x := by
  apply congrArg (refine o)
  funext j
  by_cases eq : j=i
  · subst j; simp only [Function.update_self]; rfl
  · simp only [Function.update_of_ne eq]

private theorem local_read (o : Names b l) (s : Stage) (x : Batch M k l s) (i : Fin s.count) (u : ℝ)
    (w v : Assignment b) (same : cell (nextNames o x) w=cell (nextNames o x) v) :
    trialScore o (atTime (x i) u) w=trialScore o (atTime (x i) u) v := by
  let y := Function.update x i (atTime (x i) u)
  have n : nextNames o y=nextNames o x := names o s x i u
  have at_w := Lax641446.PresentedTrials.cells o y i w
  have at_v := Lax641446.PresentedTrials.cells o y i v
  change trialScore o (y i) w=onCell y i (cell (nextNames o y) w) at at_w
  change trialScore o (y i) v=onCell y i (cell (nextNames o y) v) at at_v
  have same' : cell (nextNames o y) w=cell (nextNames o y) v := by simpa only [n] using same
  have agree := congrArg (fun z : Fin (2^(l+s.count*(3*k))) => onCell y i z) same'
  simpa only [y,Function.update_self] using at_w.trans (agree.trans at_v.symm)

private theorem read_at_level (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    (i : Fin s.count) (x : Lax641446.FrozenScoreExperiment.Sample M k 0 js) (u : ℝ) (w v : Assignment b)
    (same : Lax641446.HistoryPath.address js (pre.length+1) x w=Lax641446.HistoryPath.address js (pre.length+1) x v) :
    let old := previous Fin.elim0 pre s post (eq ▸ x.2)
    let sample := pick 0 pre s post (eq ▸ x.2) i
    trialScore old (atTime sample u) w=trialScore old (atTime sample u) v := by
  subst js
  have h := (Lax641446.GradientChain.normalize _).injective same
  exact local_read _ s _ i u w v (Lax641446Proofs.HistoryMarks.same_cell Fin.elim0 pre s post x.2 w v h)

/--
---
conclusion: Lax641446.TimedSlot.cells
---
Every sampled trial score at a specified time is constant on the fine
cell of the original history. Changing the time preserves the query
lists, including both fresh endpoint programs. The difference between
the time-1 and time-0 scores therefore has one value on that cell.
-/
theorem cells (D : Test H M) (i : Fin D.count) (x : History H M) (w : Assignment b) :
    velocity D i x (Lax641446.HistoryPath.address H.history (D.pre.length+1) x w)=slope D i x w := by
  let addr := Lax641446.HistoryPath.address H.history (D.pre.length+1) x
  have yes : ∃ v, addr v=addr w := ⟨w,rfl⟩
  unfold velocity
  rw [dif_pos yes]
  exact congrArg₂ (·-·) (read_at_level H.history D.pre D.stage D.post D.split (D.slot i) x 1 yes.choose w yes.choose_spec)
    (read_at_level H.history D.pre D.stage D.post D.split (D.slot i) x 0 yes.choose w yes.choose_spec)

private theorem affine (old : Names b l) (y : Sample M k (2^l)) (w : Assignment b) (u v : ℝ) :
    trialScore old (atTime y u) w-trialScore old (atTime y v) w=
      (u-v)*(trialScore old (atTime y 1) w-trialScore old (atTime y 0) w) := by
  rcases y with ⟨primary,tag,pair,amp,time'⟩
  rcases tag with _|⟨m,desc,χ⟩
  · simp [atTime,trialScore,decode,update]
  · let d := fun t : ℝ => ((Lax641446.PrimitivePrograms.pairEval pair,amp,t) : Data b)
    have ep (t : ℝ) : endpoints M m (desc (cell old w)) (d t) w=endpoints M m (desc (cell old w)) (d 0) w := by
      rcases m with z|⟨⟨j,e⟩|e⟩
      · rfl
      · cases e <;> rfl
      · cases e <;> rfl
    change sign χ*path M m (desc (cell old w)) (d u) w-sign χ*path M m (desc (cell old w)) (d v) w=_
    change _=(u-v)*(sign χ*path M m (desc (cell old w)) (d 1) w-sign χ*path M m (desc (cell old w)) (d 0) w)
    simp only [path,ep u,ep v,ep 1]
    change _= (u-v)*(sign χ*((1-1)*_+1*_)-sign χ*((1-0)*_+0*_))
    dsimp only [d]
    ring

private theorem geometry (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count)
    (x : World M k l (pre++s::post)) (u : ℝ) (t : ℕ) :
    let js := pre++s::post
    let y := move l pre s post i x u
    Lax641446.HistoryVariation.levelNames old js t y=Lax641446.HistoryVariation.levelNames old js t x ∧
      ∀ r, shift old js t y r=shift old js t x r := by
  induction pre generalizing l t with
  | nil =>
    cases t with
    | zero => exact ⟨rfl,fun _ => rfl⟩
    | succ t =>
      have same := names old s x.1 i u
      exact ⟨congrArg (fun p => Lax641446.HistoryVariation.levelNames p post t x.2) same, fun r =>
        funext fun w => congrArg (fun p => r.1 (cell old w)+shift p post t x.2 r.2 w) same⟩
  | cons q pre ih =>
    cases t with
    | zero => exact ⟨rfl,fun _ => rfl⟩
    | succ t =>
      obtain ⟨nm,noise⟩ := ih (nextNames old x.1) x.2 t
      exact ⟨nm,fun r => funext fun w => congrArg (r.1 (cell old w)+·) (congrFun (noise r.2) w)⟩

private theorem batch_delta (old : Names b l) (s : Stage) (x : Batch M k l s) (i : Fin s.count)
    (u v : ℝ) (w : Assignment b) :
    actual old s (Function.update x i (atTime (x i) u)) w-actual old s (Function.update x i (atTime (x i) v)) w=
      s.scale*(u-v)*(trialScore old (atTime (x i) 1) w-trialScore old (atTime (x i) 0) w) := by
  let y := fun a => Function.update x i (atTime (x i) a)
  change s.scale*(∑ j, trialScore old (y u j) w)-s.scale*(∑ j, trialScore old (y v j) w)=_
  rw [←mul_sub,←Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp only [y,Function.update_self]
    rw [affine old (x i) w u v,mul_assoc]
  · intro j _ ne
    simp [y,ne]
  · simp

private theorem world_delta (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count)
    (x : World M k l (pre++s::post)) (u v : ℝ) (w : Assignment b) :
    let js := pre++s::post
    let o := previous old pre s post x
    let z := pick l pre s post x i
    after old js (pre.length+1) (move l pre s post i x u) w=after old js (pre.length+1) (move l pre s post i x v) w+
      s.scale*(u-v)*(trialScore o (atTime z 1) w-trialScore o (atTime z 0) w) := by
  induction pre generalizing l with
  | nil =>
    let y := fun a => Function.update x.1 i (atTime (x.1 i) a)
    have q := batch_delta old s x.1 i u v w
    change actual old s (y u) w+after (nextNames old (y u)) post 0 x.2 w=
      actual old s (y v) w+after (nextNames old (y v)) post 0 x.2 w+_
    rw [show nextNames old (y u)=nextNames old x.1 from names old s x.1 i u,
      show nextNames old (y v)=nextNames old x.1 from names old s x.1 i v]
    change actual old s (y u) w-actual old s (y v) w=_ at q
    change _=actual old s (y v) w+after (nextNames old x.1) post 0 x.2 w+
        s.scale*(u-v)*(trialScore old (atTime (x.1 i) 1) w-trialScore old (atTime (x.1 i) 0) w)
    linarith only [q]
  | cons q pre ih =>
    have e := ih (nextNames old x.1) x.2
    dsimp only
    change actual old q x.1 w+after (nextNames old x.1) (pre++s::post) (pre.length+1) (move _ pre s post i x.2 u) w=_
    rw [e]
    exact (add_assoc ..).symm

private theorem paired (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    (i : Fin s.count) (x : Lax641446.FrozenScoreExperiment.Sample M k 0 js) (u v : ℝ) :
    let t := pre.length+1
    let y := fun a => ((x.1,eq.symm ▸ move 0 pre s post i (eq ▸ x.2) a) : Lax641446.FrozenScoreExperiment.Sample M k 0 js)
    let o := previous Fin.elim0 pre s post (eq ▸ x.2)
    let z := pick 0 pre s post (eq ▸ x.2) i
    (∀ w, Lax641446.FrozenScoreExperiment.score Fin.elim0 js t (y u) w=Lax641446.FrozenScoreExperiment.score Fin.elim0 js t (y v) w+
      s.scale*(u-v)*(trialScore o (atTime z 1) w-trialScore o (atTime z 0) w)) ∧
    (∀ r l, shift Fin.elim0 js l (y u).2 r=shift Fin.elim0 js l x.2 r) ∧
    (∀ w, Lax641446.HistoryPath.address js t (y u) w=Lax641446.HistoryPath.address js t x w) := by
  subst js
  have g := geometry Fin.elim0 pre s post i x.2 u
  refine ⟨fun w => ?_,fun r l => (g l).2 r, fun w => congrArg (fun o => Lax641446.GradientChain.normalize _ (cell o w)) (g _).1⟩
  change start 0 _ x.1 w+after Fin.elim0 _ (pre.length+1) (move _ pre s post i x.2 u) w=_
  rw [world_delta Fin.elim0 pre s post i x.2 u v w]
  exact (add_assoc ..).symm

/--
---
conclusion: Lax641446.TimedSlot.change
---
At the selected slot the processed summand is affine in time, with
slope equal to its time-1 score minus its time-0 score. Every other
summand is fixed. Following the prefix through the history also shows
that every noise address and every refined cell stays the same.
-/
theorem change (D : Test H M) (i : Fin D.count) (x : History H M) (u v : ℝ) :
    let js := H.history
    let t := D.pre.length+1
    (∀ w, Lax641446.FrozenScoreExperiment.score Fin.elim0 js t (curve D i x u) w=
      Lax641446.FrozenScoreExperiment.score Fin.elim0 js t (curve D i x v) w+D.stage.scale*(u-v)*slope D i x w) ∧
    (∀ r l, shift Fin.elim0 js l (curve D i x u).2 r=shift Fin.elim0 js l x.2 r) ∧
    (∀ w, Lax641446.HistoryPath.address js t (curve D i x u) w=Lax641446.HistoryPath.address js t x w) :=
  paired H.history D.pre D.stage D.post D.split (D.slot i) x u v

/--
---
conclusion: Lax641446.TimedSlot.derivative
---
Center the scalar time parameter at the specified time in the rebuilt
history. The increment of the score in each occupied fine cell is the
scaled time increment times its endpoint difference. Apply the history
derivative to this vector of increments and translate time back.
-/
theorem derivative (D : Test H M) (i : Fin D.count) (x : History H M) (h : Score b → Bool) (mh : Measurable h) (u : ℝ) :
    let t := D.pre.length+1
    HasDerivAt (fun a => Lax641446.AdjacentNoise.average H D.pre.length t h (curve D i x a))
      (D.stage.scale*∑ c, velocity D i x c*vector (M:=M) H h t (curve D i x u) c) u := by
  let js := H.history
  let t := D.pre.length+1
  let y := curve D i x u
  let B := Lax641446.FrozenScoreExperiment.score Fin.elim0 js t y
  let f := fun a => Lax641446.AdjacentNoise.average H D.pre.length t h (curve D i x a)
  let d := fun z => D.stage.scale*velocity D i x z
  have valid : t≤js.length := by change D.pre.length+1≤H.history.length; rw [D.split,List.length_append,List.length_cons]; omega
  have du := Lax641446.HistoryPath.derivative H t valid h mh y d
  have cu := Lax641446.TimedSlot.change D i x u u
  have eq (v : ℝ) : f (u+v)=Lax641446.HistoryPath.value js H.radius t y B h (v • d) := by
    have cv := Lax641446.TimedSlot.change D i x (u+v) u
    apply integral_congr_ae
    filter_upwards with r
    apply congrArg (fun s : Score b => indicator (h s))
    funext w
    change Lax641446.FrozenScoreExperiment.score Fin.elim0 js t (curve D i x (u+v)) w+shift Fin.elim0 js t (curve D i x (u+v)).2 r w =
      Lax641446.FrozenScoreExperiment.score Fin.elim0 js t y w+shift Fin.elim0 js t y.2 r w+
        v*(D.stage.scale*velocity D i x (Lax641446.HistoryPath.address js t y w))
    rw [cv.1 w,cv.2.1 r t,cu.2.1 r t,cu.2.2 w,Lax641446.TimedSlot.cells]
    ring
  have coef : (∑ c, d c*vector (M:=M) H h t y c)=D.stage.scale*∑ c, velocity D i x c*vector (M:=M) H h t y c := by
    simp only [d,mul_assoc,Finset.mul_sum]
  rw [coef,←funext eq] at du
  let q := D.stage.scale*∑ c, velocity D i x c*vector (M:=M) H h t y c
  have center : HasDerivAt (fun v => f (u+v)) q (u-u) := by simpa only [sub_self] using du
  have comp := center.comp (h:=fun a => a-u) u ((hasDerivAt_id u).sub_const u)
  change HasDerivAt (fun a => f (u+(a-u))) (q*1) u at comp
  simpa only [show ∀ a : ℝ, u+(a-u)=a by intro a; ring,mul_one] using comp

/--
---
conclusion: Lax641446.TimedSlot.empty
---
Translate the score in just the specified formal cell. No assignment
reads that coordinate, so the translated lookup is constant. Uniqueness
of its scalar derivative makes the gradient coordinate zero.
-/
theorem empty (H : Plan U k) (t : ℕ) (valid : t≤H.history.length) (x : History H M) (h : Score b → Bool)
    (mh : Measurable h) (c : Fin (count k H.history t)) (unoccupied : ∀ w, Lax641446.HistoryPath.address H.history t x w≠c) :
    vector (M:=M) H h t x c=0 := by
  let B := Lax641446.FrozenScoreExperiment.score Fin.elim0 H.history t x
  let d : Lax641446.CellSmoothing.Vec (count k H.history t) := Pi.single c 1
  let F := Lax641446.HistoryPath.value H.history H.radius t x B h
  have du := Lax641446.HistoryPath.derivative H t valid h mh x d
  have same (u : ℝ) : F (u • d)=F 0 := by
    apply integral_congr_ae
    filter_upwards with r
    apply congrArg (fun s : Score b => indicator (h s))
    funext w
    change _+u*d (Lax641446.HistoryPath.address H.history t x w)=_+0
    simp [d,unoccupied w]
  change HasDerivAt (fun a : ℝ => F (a • d)) _ 0 at du
  rw [funext same] at du
  simpa [d,Pi.single_apply,ite_mul,Finset.sum_ite_eq'] using du.unique (hasDerivAt_const (0:ℝ) (F 0))

end
end Lax641446Proofs.TimedSlot
