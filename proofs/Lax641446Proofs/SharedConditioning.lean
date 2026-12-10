import Lax641446.SharedConditioning
import Lax641446Proofs.AmplitudeVariation
import Lax641446Proofs.RedrawnSlot

namespace Lax641446Proofs.SharedConditioning
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.PresentedForcing Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.PrimaryHistories Lax641446.SharedSlotPath Lax641446.SharedConditioning
open Lax641446.ScoreCells Lax641446.ScoreCapture Lax641446.FormulaCapture Lax641446.RedrawnSlot
open Lax641446.ForcedHistory Lax641446.HistoryAmplitudes Lax641446Proofs.ScoreErasureProduct
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

private theorem slot_ext {js : List Stage} {u v : HalfSlot js} (j : u.1.val=v.1.val) (i : u.2.val=v.2.val) : u=v := by
  rcases u with ⟨j₁,i₁⟩
  rcases v with ⟨j₂,i₂⟩
  obtain rfl : j₁=j₂ := Fin.ext j
  exact congrArg (Sigma.mk j₁) (Fin.ext i)

private theorem set_primary (l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count)
    (a : ℝ) (v v' : HalfSlot (pre++s::post) → Program b k × ℝ)
    (off : ∀ u, u≠position pre s post i → v' u=v u)
    (on : v' (position pre s post i)=((v (position pre s post i)).1,a))
    (y : World M k l (pre++s::post)) :
    withPrimary l _ v' y=retune l pre s post i a (withPrimary l _ v y) := by
  induction pre generalizing l with
  | nil =>
    let q (u : Fin s.count) : HalfSlot (s::post) := ⟨0,u⟩
    let tail (v : HalfSlot (s::post) → Program b k × ℝ) := fun u : HalfSlot post => v ⟨u.1.succ,u.2⟩
    have tails : tail v'=tail v := funext fun u => off _ (fun eq => Fin.succ_ne_zero u.1 (congrArg Sigma.fst eq))
    change (_,withPrimary _ _ (tail v') y.2)=(_,withPrimary _ _ (tail v) y.2)
    refine Prod.ext ?_ (congrArg (fun g => withPrimary _ _ g y.2) tails)
    funext j
    by_cases eq : j=i
    · subst j
      change (v' (q i),(y.1 i).2) = Function.update (fun j => (v (q j),(y.1 j).2)) i (((v (q i)).1,a),(y.1 i).2) i
      rw [Function.update_self]
      exact congrArg (fun z => (z,(y.1 i).2)) on
    · have other := off (q j) (fun h => eq (Fin.ext (congrArg (fun t : HalfSlot (s::post) => t.2.val) h)))
      change (v' (q j),(y.1 j).2) = Function.update (fun j => (v (q j),(y.1 j).2)) i (((v (q i)).1,a),(y.1 i).2) j
      simp only [other,Function.update_of_ne eq]
  | cons t pre ih =>
    let js := pre++s::post
    let lift (u : HalfSlot js) : HalfSlot (t::js) := ⟨u.1.succ,u.2⟩
    let p := position pre s post i
    have key : position (t::pre) s post i=lift p := rfl
    have inj : Function.Injective lift := by
      intro u w eq
      apply slot_ext
      · exact Nat.succ.inj (congrArg (fun a : HalfSlot (t::js) => a.1.val) eq)
      · exact congrArg (fun a : HalfSlot (t::js) => a.2.val) eq
    have head (j : Fin t.count) : v' ⟨(0 : Fin (js.length+1)),j⟩=v ⟨(0 : Fin (js.length+1)),j⟩ :=
      off _ (fun eq => Fin.succ_ne_zero p.1 ((congrArg Sigma.fst (eq.trans key)).symm))
    exact Prod.ext (funext fun j => congrArg (fun z => (z,(y.1 j).2)) (head j))
      (ih _ (v ∘ lift) (v' ∘ lift) (fun u ne => off _ (fun eq => ne (inj (eq.trans key)))) on y.2)

private theorem commute (l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count) (a : ℝ)
    (d : Trial M k (2^(endSize k l pre))) (y : World M k l (pre++s::post)) :
    changeTrial l pre s post i d (retune l pre s post i a y)=retune l pre s post i a (changeTrial l pre s post i d y) := by
  induction pre generalizing l with
  | nil =>
    change (_,_) = (_,_)
    refine Prod.ext ?_ rfl
    funext j
    by_cases eq : j=i
    · subst j; simp only [retune,changeTrial,insertTrial,Function.update_self]
    · simp only [retune,changeTrial,insertTrial,Function.update_self,Function.update_of_ne eq]
  | cons t pre ih => exact Prod.ext rfl (ih _ d y.2)

private theorem paired {js : List Stage} (pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    (i : Fin s.count) (x : Labels b k js) (y : Lax641446.AdjacentNoise.History M k js)
    (d : Trial M k (2^(endSize k 0 pre))) (a : ℝ) :
    let u := (active pre s post eq i,true)
    let draw := fun x' => change pre s post eq i (Lax641446.PrimaryHistories.rebuild js x' y) d
    draw (Function.update x u a) = ((draw x).1,eq.symm ▸ retune 0 pre s post i a (eq ▸ (draw x).2)) := by
  subst js
  let js := pre++s::post
  let p := position pre s post i
  let e := halvesEquiv (halves js)
  let v (x : Labels b k js) (u : Slot (halves js)) := (x (u,false),x (u,true))
  let u := e (.inr p)
  let x' := Function.update x (u,true) a
  have prg (j : Slot (halves js)) : x' (j,false)=x (j,false) := Function.update_of_ne (fun e => Bool.false_ne_true (congrArg Prod.snd e)) ..
  have both (j : Slot (halves js)) (h : j≠u) : v x' j=v x j :=
    Prod.ext (prg j) (Function.update_of_ne (fun e => h (congrArg Prod.fst e)) ..)
  have frozen : (fun j => v x' (e (.inl j)))=(fun j => v x (e (.inl j))) :=
    funext fun j => both _ (fun h => Sum.inl_ne_inr (e.injective h))
  have live := set_primary (M:=M) (k:=k) 0 pre s post i a (fun j => v x (e (.inr j))) (fun j => v x' (e (.inr j)))
    (fun j ne => both _ (fun h => ne (Sum.inr.inj (e.injective h))))
    (Prod.ext (prg u) (Function.update_self ..)) y.2
  refine Prod.ext (congrArg (fun f => withPrimary _ js f y.1) frozen) ?_
  exact (congrArg (changeTrial _ pre s post i d) live).trans (commute 0 pre s post i a d _)

/--
---
conclusion: Lax641446.SharedConditioning.amplitude
---
Restore the labelled primaries in the two independent histories. Only the
chosen slot of the active half sees the updated amplitude. Replacing its
auxiliary trial commutes with this update, including when it is a
replacement trial.
-/
theorem amplitude (D : Test H M) (i : Fin D.count) (x : Labels b k H.history) (z : History H M × D.Extra) (a : ℝ) :
    D.draw ((put D i x a,i),z)=curve D i (D.draw ((x,i),z)) a :=
  paired D.pre D.stage D.post D.split (D.slot i) x z.1 (force D.req z.2.1 z.2.2) a

private theorem pick_change (l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count)
    (d : Trial M k (2^(endSize k l pre))) (y : World M k l (pre++s::post)) :
    (Lax641446.HistoryMarks.pick l pre s post (changeTrial l pre s post i d y) i).2=d := by
  induction pre generalizing l with
  | nil => simp [Lax641446.HistoryMarks.pick,changeTrial]
  | cons t pre ih => exact ih _ d y.2

private theorem cast_cancel {js js' : List Stage} (e : js=js') (y : World M k 0 js') :
    (e ▸ (e.symm ▸ y) : World M k 0 js')=y := by subst js; rfl

theorem sample_redraw (D : Test H M) (i : Fin D.count) (z : History H M × Payload D) :
    (sample D i (redraw D i z)).2=z.2 := by
  simpa only [sample,redraw,Lax641446.RedrawnSlot.change,cast_cancel] using pick_change 0 D.pre D.stage D.post (D.slot i) z.2 (D.split ▸ z.1.2)

theorem sample_draw (D : Test H M) (sh : D.req=none) (i : Fin D.count) (x : Labels b k H.history) (z : History H M × D.Extra) :
    (sample D i (D.draw ((x,i),z))).2.1=none := by
  have eq : D.draw ((x,i),z)=redraw D i (Lax641446.PrimaryHistories.rebuild H.history x z.1,(none,z.2.2)) := by
    simp only [Test.draw,Lax641446.ForcedHistory.rebuild,sh,force,redraw,Lax641446.RedrawnSlot.change]
  rw [eq,sample_redraw]

private theorem tag_integral (D : Test H M) (P : Sampler M k) (f : Fresh b k → ℝ) (mf : Measurable f) (C : ℝ) (cap : ∀ z, |f z|≤C) :
    let J := 2^(endSize k 0 D.pre)
    (∫ t, if t.1=none then f t.2 else 0 ∂payloadLaw D P)=
      (1-D.stage.rate)*∫ z, f z ∂freshLaw P (chosen (J:=J) none) := by
  let R := max 1 C
  have pos : 0<R := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  let g := fun z => f z/R
  have bound (z) : |g z|≤1 := by
    rw [show |g z|=|f z|/R by simp [g,abs_div,abs_of_pos pos],div_le_iff₀ pos,one_mul]
    exact (cap z).trans (le_max_right ..)
  have eq := Lax641446Proofs.MarkedTrials.atTag P (2^(endSize k 0 D.pre)) D.stage.rate D.stage.lower D.stage.upper none g (mf.div_const R) bound
  have restore z : R*g z=f z := by dsimp only [g]; field_simp
  have tagged_eq (t : Payload D) : (if t.1=none then f t.2 else 0)=R*(if t.1=none then g t.2 else 0) := by
    split_ifs <;> simp [restore]
  dsimp only
  simp_rw [tagged_eq]
  rw [integral_const_mul]
  change R*(∫ t, if t.1=none then g t.2 else 0 ∂Lax641446.PresentedTrials.trialLaw P _ _ _ _)=_
  rw [eq]
  change R*((1-D.stage.rate)*_) = _
  rw [mul_left_comm,←integral_const_mul]
  simp_rw [restore]

/--
---
conclusion: Lax641446.SharedConditioning.expectation
---
Redraw the auxiliary trial with every primary label fixed. On the
shared tag the auxiliary sample has the forced fresh-data law. Sum over
the other tags, where the restricted observable vanishes. The unused
uniform descriptor integrates to one in the forced experiment.
-/
theorem expectation (D : Test H M) (P : Sampler M k) (sh : D.req=none) (i : Fin D.count) (x : Labels b k H.history)
    (f : History H M → ℝ) (mf : Measurable f) (C : ℝ) (bound : ∀ y, |f y|≤C) :
    let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
    (∫ y, tagged D i f (Lax641446.PrimaryHistories.rebuild H.history x y) ∂ρ)=
      (1-D.stage.rate)*∫ z, f (D.draw ((x,i),z)) ∂ρ.prod (D.extraLaw P) := by
  let η := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let τ := payloadLaw D P
  let J := 2^(endSize k 0 D.pre)
  let R := freshLaw P (chosen (J:=J) none)
  let T := (Lax641446.PrimaryScoreLaw.pmf (Lax641446.FourCalibration.uniform (Fin J → Bool) inferInstance)).toMeasure
  have pη : IsProbabilityMeasure η := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  have pτ : IsProbabilityMeasure τ := Lax641446Proofs.PresentedForcing.trialPr P _ _ _ _
  have pR : IsProbabilityMeasure R := by unfold R freshLaw; infer_instance
  have pT : IsProbabilityMeasure T := inferInstanceAs (IsProbabilityMeasure (Lax641446.PrimaryScoreLaw.pmf _).toMeasure)
  let applyTrial := fun z : History H M × Payload D => redraw D i (Lax641446.PrimaryHistories.rebuild H.history x z.1,z.2)
  let insertPayload := fun z : History H M × Fresh b k => (z.1,((none,z.2) : Payload D))
  let g := fun z => f (applyTrial z)
  have mk : Measurable insertPayload := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have m := (Lax641446Proofs.PrimaryHistories.coupling P H.history).measurable.comp (measurable_const (a:=x) |>.prodMk measurable_id)
  have ma : Measurable applyTrial := (Lax641446Proofs.RedrawnSlot.law D P i).measurable.comp ((m.comp measurable_fst).prodMk measurable_snd)
  have rf : Regular g := ⟨mf.comp ma,C,fun z => bound _⟩
  have tag_m : MeasurableSet {y : History H M | (sample D i y).2.1=none} :=
    measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (Lax641446Proofs.AmplitudeVariation.sample_m D P i))) measurable_const
  have rt : Regular (tagged D i f) :=
    ⟨Measurable.ite tag_m mf measurable_const, |C|, fun y => by
      by_cases yes : (sample D i y).2.1=none <;> simp [tagged,yes,(bound y).trans (le_abs_self C)]⟩
  have shared_eq : (∫ z, f (D.draw ((x,i),z)) ∂η.prod (D.extraLaw P))=∫ z, g (insertPayload z) ∂η.prod R := by
    let discard := fun z : History H M × D.Extra => (z.1,z.2.2)
    have mp : MeasurePreserving discard (η.prod (D.extraLaw P)) (η.prod R) := by
      have ex : D.extraLaw P=T.prod R := by simp only [Test.extraLaw,mode,sh,Option.elim_none]; rfl
      rw [ex]
      exact (MeasurePreserving.id η).prod (measurePreserving_snd (μ:=T) (ν:=R))
    have eq (z : History H M × D.Extra) : D.draw ((x,i),z)=applyTrial (insertPayload (discard z)) := by
      simp only [Test.draw,Lax641446.ForcedHistory.rebuild,sh,force,applyTrial,insertPayload,discard,redraw,Lax641446.RedrawnSlot.change]
    simp only [eq]
    exact Lax641446Proofs.PrimaryPresentations.pushed mp _ ((rf.comp mk).1)
  dsimp only
  rw [←Lax641446Proofs.RedrawnSlot.conditional D P i x _ rt.1,shared_eq]
  change (∫ z, tagged D i f (applyTrial z) ∂η.prod τ)=(1-D.stage.rate)*∫ z, g (insertPayload z) ∂η.prod R
  rw [integral_prod _ ((rt.comp ma).integrable _),integral_prod _ ((rf.comp mk).integrable _),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have point (t : Payload D) : tagged D i f (applyTrial (y,t))=if t.1=none then g (insertPayload (y,t.2)) else 0 := by
    rcases t with ⟨tag,v⟩
    cases tag <;> simp [tagged,applyTrial,sample_redraw,g,insertPayload]
  simp only [point]
  exact tag_integral D P _ (((rf.comp mk).comp (measurable_const.prodMk measurable_id)).1) C (fun v => bound _)

end
end Lax641446Proofs.SharedConditioning
