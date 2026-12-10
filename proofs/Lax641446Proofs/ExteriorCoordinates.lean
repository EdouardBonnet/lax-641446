import Lax641446.ExteriorCoordinates
import Lax641446Proofs.SharedStages
import Lax641446Proofs.CoarseBackground

namespace Lax641446Proofs.ExteriorCoordinates
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.HistoryNoise
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.PresentedTrials
open Lax641446.PrimaryHistories Lax641446.ForcedProjections Lax641446.ScoreCapture Lax641446.FormulaCapture
open Lax641446.ScoreMarginals Lax641446.SharedStages Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.ExteriorCoordinates Lax641446.RedrawnSlot Lax641446.ForcedHistory Lax641446.FiniteWeights
open Lax641446.PresentedForcing
open scoped Classical
noncomputable section
variable {b k l : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

theorem outside_frozen (js : List Stage) (i : HalfSlot js) : halvesEquiv (halves js) (.inr i)∉exterior js := by
  rcases i with ⟨j,i⟩
  intro hi
  obtain ⟨u,_,eq⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hi).2
  let e : Fin (halves js j) ⊕ Fin (halves js j) ≃ Fin (2*halves js j) :=
    finSumFinEquiv.trans (finCongr (two_mul _).symm)
  exact Sum.inl_ne_inr (e.injective (show e (.inl u)=e (.inr i) from eq))

private theorem replace (l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count)
    (a a' : HalfSlot (pre++s::post) → Program b k × ℝ)
    (off : ∀ u, u≠position pre s post i → a' u=a u)
    (trial : Trial M k (2^(endSize k l pre))) (x : World M k l (pre++s::post)) :
    changeTrial l pre s post i trial (withPrimary l _ a' x)=
      install l pre s post i (a' (position pre s post i),trial) (withPrimary l _ a x) := by
  induction pre generalizing l with
  | nil =>
    let q (u : Fin s.count) : HalfSlot (s::post) := ⟨0,u⟩
    let suffix (v : HalfSlot (s::post) → Program b k × ℝ) (u : HalfSlot post) := v ⟨u.1.succ,u.2⟩
    have tails : suffix a'=suffix a := funext fun u => off _ (fun e => Fin.succ_ne_zero u.1 (congrArg Sigma.fst e))
    change (_,withPrimary _ post (suffix a') x.2)=(_,withPrimary _ post (suffix a) x.2)
    refine Prod.ext ?_ (congrArg (fun v => withPrimary _ post v x.2) tails)
    funext j
    change Function.update (fun v => (a' (q v),(x.1 v).2)) i (a' (q i),trial) j =
      Function.update (fun v => (a (q v),(x.1 v).2)) i (a' (q i),trial) j
    by_cases eq : j=i
    · subst j; simp only [Function.update_self]
    · have apart := off (q j) (fun e => eq (Fin.ext (congrArg (fun t : HalfSlot (s::post) => t.2.val) e)))
      simp only [Function.update_of_ne eq]
      exact congrArg (fun v => (v,(x.1 j).2)) apart
  | cons t pre ih =>
    let js := pre++s::post
    let p := position pre s post i
    let lift (u : HalfSlot js) : HalfSlot (t::js) := ⟨u.1.succ,u.2⟩
    have key : position (t::pre) s post i=lift p := rfl
    have inj : Function.Injective lift := fun _ _ e => Sum.inr.inj ((Lax641446Proofs.PrimaryHistories.headTail t js).injective e)
    have head (v : Fin t.count) : a' ⟨(0 : Fin (js.length+1)),v⟩=a ⟨(0 : Fin (js.length+1)),v⟩ :=
      off _ (fun e => Fin.succ_ne_zero p.1 ((congrArg Sigma.fst (e.trans key)).symm))
    exact Prod.ext (funext fun j => congrArg (fun v => (v,(x.1 j).2)) (head j))
      (ih _ (a ∘ lift) (a' ∘ lift) (fun u ne => off _ (fun e => ne (inj (e.trans key)))) trial x.2)

private theorem paired (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    (i : Fin s.count) (x y : Labels b k js) (z : Lax641446.AdjacentNoise.History M k js) (trial : Trial M k (2^(endSize k 0 pre))) :
    let j := active pre s post eq i
    let v := splice (both (exterior js) j) x y
    let z' := change pre s post eq i (Lax641446.PrimaryHistories.rebuild js v z) trial
    start 0 js z'.1=frozenScore js x ∧
      (eq ▸ z'.2)=install 0 pre s post i ((x (j,false),x (j,true)),trial) (eq ▸ (Lax641446.PrimaryHistories.rebuild js y z).2) := by
  subst js
  let js := pre++s::post
  let e := halvesEquiv (halves js)
  let p := position pre s post i
  let j := e (.inr p)
  let S := both (exterior js) j
  let v := splice S x y
  let pair := fun (m : Labels b k js) (u : Slot (halves js)) => (m (u,false),m (u,true))
  have kept (u : HalfSlot js) (d : Bool) : (e (.inl u),d)∈S :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Lax641446Proofs.SharedStages.frozen_left js u⟩))
  have sup (u : HalfSlot js) : pair v (e (.inl u))=pair x (e (.inl u)) := by
    unfold pair v splice
    rw [if_pos (kept u false),if_pos (kept u true)]
  have on : pair v j=(x (j,false),x (j,true)) := by
    have pr : (j,false)∈S := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    have am : (j,true)∈S := Finset.mem_insert_self ..
    simp only [pair,v,splice,if_pos pr,if_pos am]
  have off (u : HalfSlot js) (ne : u≠p) (d : Bool) : (e (.inr u),d)∉S := by
    have diff : e (.inr u)≠j := fun q => ne (Sum.inr.inj (e.injective q))
    simp [S,both,present,diff,show e (.inr u)∉exterior js from outside_frozen js u]
  have rest (u : HalfSlot js) (ne : u≠p) : pair v (e (.inr u))=pair y (e (.inr u)) := by
    simp only [pair,v,splice,if_neg (off u ne false),if_neg (off u ne true)]
  dsimp only
  constructor
  · funext w
    have eq₁ := Lax641446Proofs.PrimaryHistories.halfStart (M:=M) (k:=k) 0 js (fun u => pair v (e (.inl u))) z.1 w
    exact eq₁.trans (Finset.sum_congr rfl fun u _ => congrArg (fun v : Program b k × ℝ => (js.get u.1).scale*v.2*indicator (v.1.eval w)) (sup u))
  · have eq₂ := replace (M:=M) (k:=k) 0 pre s post i (fun u => pair y (e (.inr u))) (fun u => pair v (e (.inr u))) rest trial z.2
    exact eq₂.trans (congrArg (fun a => install 0 pre s post i (a,trial) (Lax641446.PrimaryHistories.rebuild js y z).2) on)

/--
---
conclusion: Lax641446.ExteriorCoordinates.coordinates
---
The two labelled halves are disjoint. The splice fixes every frozen
primary and its amplitude, and fixes exactly the distinguished pair in
the active half. Restoring the other active pairs from fresh labels gives
the ordinary restored history outside that slot. Installing the specified
trial replaces the whole distinguished draw.
-/
theorem coordinates (D : Test H M) (i : Fin D.count) (x y : Labels b k H.history) (z : History H M × D.Extra) :
    let j := Lax641446.RedrawnSlot.label D i
    let v := splice (both (exterior H.history) j) x y
    let h := D.draw ((v,i),z)
    let w := Lax641446.PrimaryHistories.rebuild H.history y z.1
    let trial := Lax641446.ForcedHistory.force D.req z.2.1 z.2.2
    start 0 H.history h.1=frozenScore H.history x ∧
      (D.split ▸ h.2) = install 0 D.pre D.stage D.post (D.slot i) ((x (j,false),x (j,true)),trial) (D.split ▸ w.2) :=
  paired H.history D.pre D.stage D.post D.split (D.slot i) x y z.1 (force D.req z.2.1 z.2.2)

private theorem split_install (l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count)
    (t : Sample M k (2^(endSize k l pre))) (x : World M k l (pre++s::post)) :
    let p := Lax641446.HistorySplit.split l pre (s::post) x
    Lax641446.HistorySplit.split l pre (s::post) (install l pre s post i t x)=
      (p.1,Function.update p.2.1 i t,p.2.2) := by
  induction pre generalizing l with
  | nil => rfl
  | cons a pre ih =>
    exact congrArg (fun z : World M k (nextSize k l a) pre ×
      World M k (endSize k (nextSize k l a) pre) (s::post) => ((x.1,z.1),z.2)) (ih _ t x.2)

/--
---
conclusion: Lax641446.ExteriorCoordinates.separate
---
Project the history to the outside variables and the current batch.
Inserting one labelled trial in this batch changes just its coordinate.
The prefix, suffix and coarse smoothing noise are preserved pointwise.
-/
theorem separate (l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count)
    (t : Sample M k (2^(endSize k l pre))) (x : World M k l (pre++s::post)) (r : Noise k l (pre++s::post)) :
    let z := Lax641446.CoarseBackground.separate l pre s post (x,r)
    Lax641446.CoarseBackground.separate l pre s post (install l pre s post i t x,r)=
      (z.1,Function.update z.2 i t) := by
  simp only [Lax641446.CoarseBackground.separate,split_install]

end
end Lax641446Proofs.ExteriorCoordinates
