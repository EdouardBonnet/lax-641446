import Lax641446.LinkedScores
import Lax641446Proofs.WorldCoupling

namespace Lax641446Proofs.LinkedScores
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
open Lax641446.LinkedScores
set_option backward.isDefEq.respectTransparency false

variable {b d k : ℕ} {M : Tests b} {N : Tests d} {r : Relabel M N}
    {R : Cube b → Cube d → Prop} {U : Parameters}
variable {w : Cube b} {v : Cube d} {l J : ℕ} {o : Names b l} {p : Names d l}

theorem eval_eq (hv : R w v) {x : Program b k} {y : Program d k} (h : Reads R x y) :
    x.eval w=y.eval v := by
  rw [Program.eval,Program.eval,h.1,h.2 _ _ hv]

theorem entries (hv : R w v) {x : Sample M k J} {y : Sample N k J} (h : Linked r R x y)
    (t : Fin 3) : restrictBits (entry (questions x) t).names w =
      restrictBits (entry (questions y) t).names v := by
  have a := h.1.2 w v hv
  have f := h.2.2.2.1.2 w v hv
  have g := h.2.2.2.2.1.2 w v hv
  simp only [questions,←h.2.2.1]
  cases hx : x.2.1 <;> fin_cases t <;> first | exact a | exact f | exact g | rfl

theorem next_eq (hv : R w v) (ho : cell o w=cell p v)
    {s : Stage} {x : Batch M k l s} {y : Batch N k l s} (h : ∀ i, Linked r R (x i) (y i)) :
    cell (nextNames o x) w=cell (nextNames p y) v := by
  have a : restrictBits o w=restrictBits p v := (number _).injective ho
  apply congrArg (number _)
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [restrictBits,nextNames,refine,Fin.addCases_left] using congrFun a j
  · let z := (finProdFinEquiv (m:=s.count) (n:=3*k)).symm j
    let u := (finProdFinEquiv (m:=3) (n:=k)).symm z.2
    simpa only [restrictBits,nextNames,refine,Fin.addCases_right] using
      congrFun (entries hv (h z.1) u.1) u.2

theorem endpoint (hv : R w v) (m : Mode M) (σ : Bool) {a : Fresh b k} {a' : Fresh d k}
    (h : Payload R a a') :
    endpoints M m σ (Lax641446.PrimitivePrograms.pairEval a.1,a.2) w =
    endpoints N (modesMap r m) σ (Lax641446.PrimitivePrograms.pairEval a'.1,a'.2) v := by
  simp only [endpoints,Lax641446.PrimitivePrograms.pairEval,eval_eq hv h.1,eval_eq hv h.2.1,h.2.2]
  rcases m with i|⟨⟨i,j⟩,t⟩|t
  · rfl
  · cases t <;> rfl
  · cases t <;> rfl

theorem trial (hv : R w v) (ho : cell o w=cell p v)
    {x : Sample M k (2^l)} {y : Sample N k (2^l)} (h : Linked r R x y) :
    trialScore o x w=trialScore p y v := by
  simp only [trialScore,decode,Lax641446.ScorePathMenu.update,←h.2.2.1,h.2.1,eval_eq hv h.1,ho]
  cases hx : x.2.1 with
  | none => rfl
  | some a =>
    have e := endpoint (r:=r) hv a.1 (a.2.1 (cell p v)) h.2.2.2
    change sign a.2.2 * path M a.1 (a.2.1 (cell p v)) _ w =
      sign a.2.2 * path N (modesMap r a.1) (a.2.1 (cell p v)) _ v
    unfold path
    rw [e]
    simp only [h.2.2.2.2.2]

theorem initial (hv : R w v) (js : List Stage) (x : World M k l js) (y : World N k l js)
    (h : All r R k l js x y) : start l js x w=start l js y v := by
  induction js generalizing l with
  | nil => rfl
  | cons s js ih =>
    simp only [All] at h
    simp only [start,Pi.add_apply,primary,ih _ _ h.2]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [(h.1 i).2.1,eval_eq hv (h.1 i).1]

theorem processed (hv : R w v) (ho : cell o w=cell p v) (js : List Stage) (t : ℕ)
    (x : World M k l js) (y : World N k l js) (h : All r R k l js x y) :
    after o js t x w=after p js t y v ∧
    cell (levelNames o js t x) w=cell (levelNames p js t y) v ∧
    ∀ z, shift o js t x z w=shift p js t y z v := by
  induction js generalizing l t with
  | nil => simp [after,levelNames,shift,ho]
  | cons s js ih =>
    have st := initial hv _ _ _ h
    simp only [All] at h
    cases t with
    | zero => exact ⟨st,ho,fun z => congrArg z.1 ho⟩
    | succ t =>
      have e := ih (next_eq hv ho h.1) t _ _ h.2
      refine ⟨?_,e.2.1,?_⟩
      · simp only [after,Pi.add_apply,actual,e.1]
        rw [Finset.sum_congr rfl (fun i _ => trial hv ho (h.1 i))]
      · intro z
        simp only [shift,ho,e.2.2]

theorem empty (w : Cube b) (v : Cube d) :
    cell (Fin.elim0 : Names b 0) w=cell (Fin.elim0 : Names d 0) v :=
  congrArg (number 0) (funext fun i => Fin.elim0 i)

theorem frozen (hv : R w v) {js : List Stage} {x : WorldPair M k js} {y : WorldPair N k js}
    (h : Noisy r R k js x y) (t : ℕ) :
    Lax641446.FrozenScoreExperiment.score Fin.elim0 js t x.1 w =
      Lax641446.FrozenScoreExperiment.score Fin.elim0 js t y.1 v :=
  congrArg₂ (· + ·) (initial hv _ _ _ h.1.1) (processed hv (empty _ _) js t _ _ h.1.2).1

theorem noise (hv : R w v) {js : List Stage} {x : WorldPair M k js} {y : WorldPair N k js}
    (h : Noisy r R k js x y) (t : ℕ) :
    shift Fin.elim0 js t x.1.2 x.2 w=shift Fin.elim0 js t y.1.2 y.2 v := by
  rw [h.2]
  exact (processed hv (empty _ _) js t _ _ h.1.2).2.2 _

/--
---
conclusion: Lax641446.LinkedScores.scores
---
Induct on the number of batches. Each slot uses the same selected
path and the same answers, hence contributes the same score. The
updated cell labels agree and so do all the noise evaluations.
-/
theorem scores (js : List Stage) (x : WorldPair M k js) (y : WorldPair N k js)
    (h : Noisy r R k js x y) (j t : ℕ) :
    Related R (first js x) (first js y) ∧ Related R (second js j x) (second js j y) ∧
    Related R (score js j t x) (score js j t y) ∧ Related R (base js j t x) (base js j t y) := by
  refine ⟨fun _ _ hv => frozen hv h _,fun _ _ hv => congrArg₂ (· + ·) (frozen hv h _) (noise hv h _),
    fun _ _ hv => congrArg₂ (· + ·) (frozen hv h _) (noise hv h _),?_⟩
  intro w v hv
  cases j with
  | zero => exact congrArg₂ (· + ·) (frozen hv h t) (show (0:ℝ)=0 from rfl)
  | succ j => exact congrArg₂ (· + ·) (frozen hv h t) (noise hv h j)

/--
---
conclusion: Lax641446.LinkedScores.labels
---
Each stage appends corresponding answer lists, padding unused
questions on both sides. Applying the same numbering preserves
the equality of level labels.
-/
theorem labels (H : Plan U k) (j : ℕ) (x : WorldPair M k H.history) (y : WorldPair N k H.history)
    (h : Noisy r R k H.history x y) (w : Cube b) (v : Cube d) (hv : R w v) :
    label H j x w=label H j y v := by
  exact congrArg (index H j) (processed hv (empty _ _) H.history (j+1) _ _ h.1.2).2.1

theorem part (hv : R w v) (ho : cell o w=cell p v)
    (pre : List Stage) (s : Stage) (post : List Stage)
    (x : World M k l (pre++s::post)) (y : World N k l (pre++s::post))
    (h : All r R k l (pre++s::post) x y) :
    let a := Lax641446.HistorySplit.split l pre (s::post) x
    let a' := Lax641446.HistorySplit.split l pre (s::post) y
    cell (ending o pre a.1) w=cell (ending p pre a'.1) v ∧
      ∀ i, Linked r R (a.2.1 i) (a'.2.1 i) := by
  induction pre generalizing l with
  | nil =>
    simp only [List.nil_append,All] at h
    exact ⟨ho,h.1⟩
  | cons u us ih =>
    simp only [List.cons_append,All] at h
    exact ih (next_eq hv ho h.1) _ _ h.2

/--
---
conclusion: Lax641446.LinkedScores.projection
---
Split both histories before the chosen batch. The prefix produces
the same parent label. Refinement gives equal fine labels, and
subtracting the same selected trial contributions preserves the
equality of the coarse scores.
-/
theorem projection (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    (erased : Option (Finset (Fin s.count))) (x : WorldPair M k js) (y : WorldPair N k js)
    (h : Noisy r R k js x y) (w : Cube b) (v : Cube d) (hv : R w v) :
    refined js pre s post eq x w=refined js pre s post eq y v ∧
    coarse js pre s post eq erased x w=coarse js pre s post eq erased y v := by
  subst js
  have e := part hv (empty _ _) pre s post x.1.2 y.1.2 h.1.2
  refine ⟨next_eq hv e.1 e.2,?_⟩
  have eb := fun t => (Lax641446.LinkedScores.scores _ x y h pre.length t).2.2.2 w v hv
  cases erased with
  | none => exact eb _
  | some S =>
    simp only [coarse,Pi.sub_apply,eb,selected,↓reduceIte,extract]
    rw [Finset.sum_congr rfl (fun i _ => trial hv e.1 (e.2 i))]

end
end Lax641446Proofs.LinkedScores
