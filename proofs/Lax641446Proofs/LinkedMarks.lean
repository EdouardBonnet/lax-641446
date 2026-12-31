import Lax641446.LinkedMarks
import Lax641446Proofs.LinkedScores

namespace Lax641446Proofs.LinkedMarks
open MeasureTheory Lax641446.ScoreCells Lax641446.PresentedTrials
open Lax641446.ScorePathMenu Lax641446.PrimaryScoreLaw Lax641446.ExteriorSelection
open Lax641446.WidthThreshold Lax641446.ScoreKeys Lax641446.ConditionalSlot
open Lax641446.FiniteLaws Lax641446.CommonDraws
noncomputable section
open scoped Classical ENNReal
open Lax641446.TrialCoupling Lax641446.GapReduction Lax641446.ProgramBank
open Lax641446.ScoreHistory Lax641446.ConditionalWorld Lax641446.ConditionalHistory
open Lax641446.FundedHistory Lax641446.ScoreFunding Lax641446.AdjacentNoise
open Lax641446.CumulativeComparison Lax641446.ProgramPatterns Lax641446.ForcedHistory
open Lax641446.WorldCoupling Lax641446.HistoryVariation Lax641446.HistoryNoise
open Lax641446.RoundedScores Lax641446.HistoryProjection
open Lax641446.HistoryMarks Lax641446.MarkedTrials Lax641446.ScoreMarking
open Lax641446.LinkedMarks
set_option backward.isDefEq.respectTransparency false

variable {b d k J : ℕ} {M : Tests b} {N : Tests d} {r : Relabel M N}
    {R : Cube b → Cube d → Prop} {U : Parameters}

theorem tag {x : Sample M k J} {y : Sample N k J} (h : Linked r R x y)
    (m : Mode M) (σ : Fin J → Bool) :
    tagMatch m σ x=tagMatch (modesMap r m) σ y := by
  simp only [tagMatch,←h.2.2.1]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact (tagMap r J).injective.eq_iff.symm

theorem test {X Y : Type} {n : ℕ} {x : Fin n → X} {y : Fin n → Y}
    {f : X → Bool} {g : Y → Bool} (a : ℝ) (h : ∀ i, f (x i)=g (y i)) :
    x ∈ event f a ↔ y ∈ event g a := by
  simp only [event,Set.mem_ofPred_eq,count,h]

theorem rename {X Y : Type} (e : X ≃ Y) {P : X → Prop} {Q : Y → Prop}
    (h : ∀ x, P x ↔ Q (e x)) : (∃ x, P x) ↔ ∃ y, Q y := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,(h x).1 hx⟩
  · rintro ⟨y,hy⟩
    exact ⟨e.symm y,(h _).2 (by simpa only [Equiv.apply_symm_apply] using hy)⟩

/--
---
conclusion: Lax641446.LinkedMarks.hits
---
Pair all the descriptor tests by the mode bijection. The trial
coupling preserves each Boolean summand, and the rate identities
preserve the thresholds for all three tests.
-/
theorem hits (a : Rates r) (w : Cube b) (v : Cube d) (hv : R w v) (n m : ℕ) (α : ℝ)
    (x : Fin (n+m) → Sample M k J) (y : Fin (n+m) → Sample N k J) (h : ∀ i, Linked r R (x i) (y i)) :
    x ∈ marked M k J n m α w ↔ y ∈ marked N k J n m α v := by
  have bet : beta M J α=beta N J α := by
    simp only [beta,modes,Fintype.card_congr r.vert,Fintype.card_congr r.order]
  let e : Lax641446.MarkedTrials.Family M J ≃ Lax641446.MarkedTrials.Family N J :=
    Equiv.prodCongr (modesMap r) (Equiv.refl _)
  simp only [Lax641446.MarkedTrials.marked,Set.mem_union,Set.mem_iUnion,bet,a.p]
  refine or_congr (or_congr (rename e ?_) (rename e ?_)) ?_
  · intro i
    exact test _ (fun j => tag (h (j.castAdd m)) i.1 i.2)
  · rintro ⟨i|i,σ⟩
    · change front n m x ∈ event (verticalHit i σ w) (_*target M i) ↔
        front n m y ∈ event (verticalHit (r.vert i) σ v) (_*target N (r.vert i))
      rw [a.vertical]
      apply test
      intro j
      exact congrArg₂ (· && ·) (tag (h (j.castAdd m)) (.inl i) σ)
        (LinkedScores.eval_eq hv (h (j.castAdd m)).2.2.2.1)
    · rfl
  · apply test
    intro i
    simp only [sharedHit,LinkedScores.eval_eq hv (h i).1,←(h i).2.2.1]
    cases (x i).2.1 <;> rfl

theorem chosen_batch (l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage)
    (x : World M k l (pre++s::post)) (y : World N k l (pre++s::post))
    (h : All r R k l (pre++s::post) x y) (i : Fin s.count) :
    Linked r R (pick l pre s post x i) (pick l pre s post y i) := by
  induction pre generalizing l with
  | nil =>
    simp only [List.nil_append,All] at h
    exact h.1 i
  | cons u us ih =>
    simp only [List.cons_append,All] at h
    exact ih _ _ _ h.2

theorem coords (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    (x : WorldPair M k js) (y : WorldPair N k js) (h : Noisy r R k js x y) (i : Fin s.count) :
    Linked r R (coordinate pre s post eq x i) (coordinate pre s post eq y i) := by
  subst js
  exact chosen_batch _ _ _ _ _ _ h.1.2 i

/--
---
conclusion: Lax641446.LinkedMarks.active_iff
---
A witness to activity in one history has an assignment with the same
answers in the other. Its label and all marking outcomes agree. Use
the other direction of attainability for the reverse implication.
-/
theorem active_iff (a : Rates r) (total : (∀ w, ∃ v, R w v) ∧ (∀ v, ∃ w, R w v))
    (H : Plan U k) (pre : List Stage) (s : Stage) (post : List Stage) (eq : H.history=pre++s::post)
    (n m : ℕ) (cnt : n+m=s.count) (i : Fin (Lax641446.HistoryVariation.cells H pre.length-1+1))
    (x : WorldPair M k H.history) (y : WorldPair N k H.history) (h : Noisy r R k H.history x y) :
    x ∈ active H pre s post eq n m cnt i ↔ y ∈ active H pre s post eq n m cnt i := by
  have eqv (w : Cube b) (v : Cube d) (hv : R w v) :=
    Lax641446.LinkedMarks.hits a w v hv n m s.rate (fun t => coordinate pre s post eq x (t.cast cnt))
      (fun t => coordinate pre s post eq y (t.cast cnt))
      (fun t => coords _ pre s post eq x y h (t.cast cnt))
  constructor
  · rintro ⟨w,hw,hx⟩
    obtain ⟨v,hv⟩ := total.1 w
    exact ⟨v,(Lax641446.LinkedScores.labels _ _ _ _ h w v hv).symm.trans hw,(eqv w v hv).1 hx⟩
  · rintro ⟨v,hv,hy⟩
    obtain ⟨w,hw⟩ := total.2 v
    exact ⟨w,(Lax641446.LinkedScores.labels _ _ _ _ h w v hw).trans hv,(eqv w v hw).2 hy⟩

end
end Lax641446Proofs.LinkedMarks
