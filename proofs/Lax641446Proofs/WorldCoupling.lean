import Lax641446.WorldCoupling
import Lax641446Proofs.TrialCoupling

namespace Lax641446Proofs.WorldCoupling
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
open Lax641446.WorldCoupling
set_option backward.isDefEq.respectTransparency false

variable {b d k : ℕ} {M : Tests b} {N : Tests d}

theorem change (r : Relabel M N) (R : Cube b → Cube d → Prop) (l : ℕ)
    (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count)
    (a : Lax641446.PresentedForcing.Trial M k (2^(endSize k l pre)))
    (a' : Lax641446.PresentedForcing.Trial N k (2^(endSize k l pre)))
    (ht : tagMap r _ a.1=a'.1) (hd : Payload R a.2 a'.2)
    (x : World M k l (pre++s::post)) (y : World N k l (pre++s::post))
    (h : All r R k l (pre++s::post) x y) :
    All r R k l (pre++s::post) (changeTrial l pre s post i a x) (changeTrial l pre s post i a' y) := by
  induction pre generalizing l with
  | nil =>
    simp only [List.nil_append,All,changeTrial] at h ⊢
    refine ⟨fun j => ?_,h.2⟩
    by_cases eq : j=i
    · subst j
      rw [Function.update_self,Function.update_self]
      exact ⟨(h.1 i).1,(h.1 i).2.1,ht,hd⟩
    · rw [Function.update_of_ne eq,Function.update_of_ne eq]
      exact h.1 j
  | cons u us ih =>
    simp only [List.cons_append,All,changeTrial] at h ⊢
    exact ⟨h.1,ih _ _ _ ht hd _ _ h.2⟩

theorem rebuild_pair (r : Relabel M N) (R : Cube b → Cube d → Prop)
    {js : List Stage} (pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    {n : ℕ} (slot : Fin n → Fin s.count) (req : Request M)
    (x : Draw M k n (2^(endSize k 0 pre)) js) (y : Draw N k n (2^(endSize k 0 pre)) js)
    (h : (Both r R k js x.1.1 y.1.1 ∧ x.1.2=y.1.2) ∧ (x.2.1=y.2.1 ∧ Payload R x.2.2 y.2.2)) :
    Both r R k js (rebuild pre s post eq slot req x) (rebuild pre s post eq slot (request r req) y) := by
  subst js
  refine ⟨h.1.1.1,?_⟩
  dsimp only [rebuild]
  rw [h.1.2,h.2.1]
  apply change _ _ _ _ _ _ _ _ _ _ _ _ _ h.1.1.2
  · cases req <;> rfl
  · rcases h.2.2 with ⟨h₁,h₂,h₃⟩
    cases req with
    | none => exact ⟨h₁,h₂,h₃⟩
    | some a => exact ⟨h₁,h₂,congrArg (fun t => (t.1,if a.2 then 1 else 0)) h₃⟩

variable {I : Type} {bits : Formula → ℕ} {F G : Formula} {M : Tests (bits F)} {N : Tests (bits G)}
    {U : Parameters} (H : Plan U k) (V : Menu (Option I) bits k)
    (ix : Mode M → I) (iy : Mode N → I) (r : Relabel M N)
    (z : Seed V (Copies H.history) F) (t : Seed V (Copies H.history) G)

theorem link (R : Cube (bits F) → Cube (bits G) → Prop) (align : ∀ m, ix m=iy (modesMap r m))
    (l : ℕ) (js : List Stage) (a : Seed V (Places js) F) (b : Seed V (Places js) G)
    (h : ∀ p, Lines V R (a p) (b p)) :
    Coupled (world F V ix l js a) (world G V iy l js b) (All r R k l js) := by
  induction js generalizing l with
  | nil =>
    rw [world,world]
    exact CommonDraws.weaken (CommonDraws.identical (Measure.dirac ())) (fun _ _ _ => by trivial)
  | cons j js ih =>
    rw [world,world]
    refine Lax641446.CommonDraws.pair (Lax641446.CommonDraws.array (R:=Linked r R) ?_) (ih _ _ _ (fun p => h (.inr p)))
    ·
      intro i
      unfold single
      apply Lax641446.TrialCoupling.trials r R _ _ _ _ _ _ _ _ (h (.inl i) none false)
      intro m
      dsimp only
      rw [align]
      exact ⟨h (.inl i) _ false,h (.inl i) _ true⟩

theorem rows (same : pattern (programs V _ F z)=pattern (programs V _ G t)) :
    ∀ p, Lines V (Match (programs V _ F z) (programs V _ G t)) (z p) (t p) := by
  intro p i s
  exact ⟨congrArg (fun a => a.test (p,i,s)) same,fun _ _ h => h (p,i,s)⟩

theorem combined (align : ∀ m, ix m=iy (modesMap r m))
    (same : pattern (programs V _ F z)=pattern (programs V _ G t)) :
    Coupled (history F V ix H.history (fun p => z (some p)))
      (history G V iy H.history (fun p => t (some p)))
      (Both r (Match (programs V _ F z) (programs V _ G t)) k H.history) := by
  have h := rows H V z t same
  exact Lax641446.CommonDraws.pair (link V ix iy r _ align _ _ _ _ (fun p => h (some (.inl p))))
    (link V ix iy r _ align _ _ _ _ (fun p => h (some (.inr p))))

/--
---
conclusion: Lax641446.WorldCoupling.normal
---
Pair the frozen and live batches by independent products and
adjoin identical smoothing noise to both histories.
-/
theorem normal (align : ∀ m, ix m=iy (modesMap r m))
    (same : pattern (programs V _ F z)=pattern (programs V _ G t)) :
    Coupled (main F V ix H z) (main G V iy H t)
      (Noisy r (Match (programs V _ F z) (programs V _ G t)) k H.history) := by
  have positive := fun i => ((Lax641446.FundedHistory.stages H).2.2.2 i).1
  have hp := (Lax641446.HistoryNoise.support (M:=M) k 0 H.history H.radius positive).1
  exact Lax641446.CommonDraws.pair (combined H V ix iy r z t align same) (CommonDraws.identical _)

/--
---
conclusion: Lax641446.WorldCoupling.replacement
---
Couple the reserve pair at the corresponding mode. Choose the
same replacement address and descriptor, then push both measures
through the replacement operation. Only the selected trial changes.
-/
theorem replacement (align : ∀ m, ix m=iy (modesMap r m))
    (same : pattern (programs V _ F z)=pattern (programs V _ G t))
    (P : Sampler M k) (Q : Sampler N k)
    (pre : List Stage) (s : Stage) (post : List Stage) (eq : H.history=pre++s::post)
    {n : ℕ} (pos : 0<n) (slot : Fin n → Fin s.count) (req : Request M) :
    Coupled (forced F V ix H pre s post eq pos slot req z)
      (forced G V iy H pre s post eq pos slot (request r req) t)
      (Both r (Match (programs V _ F z) (programs V _ G t)) k H.history) := by
  have e : ix (mode req) = iy (mode (request r req)) := by
    rw [align]
    cases req <;> rfl
  have hr : Coupled (reserve F V ix req (z none)) (reserve G V iy (request r req) (t none))
      (Payload (Match (programs V _ F z) (programs V _ G t))) := by
    unfold reserve
    rw [e]
    exact TrialCoupling.payload _ _ _ ⟨rows H V z t same none _ false,rows H V z t same none _ true⟩
  have left := (Lax641446.ForcedHistory.distribution H P pre s post eq pos slot req).1.measurable
  have right := (Lax641446.ForcedHistory.distribution H Q pre s post eq pos slot (request r req)).1.measurable
  unfold forced
  exact CommonDraws.map
    (Lax641446.CommonDraws.pair (Lax641446.CommonDraws.pair (combined H V ix iy r z t align same) (CommonDraws.identical _))
      (Lax641446.CommonDraws.pair (CommonDraws.identical _) hr)) left right (rebuild_pair r _ pre s post eq slot req)

end
end Lax641446Proofs.WorldCoupling
