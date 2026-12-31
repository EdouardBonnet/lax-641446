import Lax641446.RedrawnSlot
import Lax641446Proofs.ForcedProjections

namespace Lax641446Proofs.RedrawnSlot
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.PresentedForcing Lax641446.ExteriorSelection
open Lax641446.RoundedScores Lax641446.PrimaryHistories Lax641446.ForcedHistory
open Lax641446.ScoreCapture Lax641446.FormulaCapture Lax641446.ForcedProjections
open Lax641446.RedrawnSlot Lax641446.ScoreCells
open scoped Classical
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

private theorem switch {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun z : (A × B) × C => ((z.1.1,z.2),z.1.2)) ((μ.prod ν).prod ρ) ((μ.prod ρ).prod ν) :=
  (measurePreserving_prodAssoc μ ρ ν).symm.comp (((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ:=ν) (ν:=ρ))).comp (measurePreserving_prodAssoc μ ν ρ))

private theorem one {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (ρ : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] (f : A × B → A) (mp : MeasurePreserving f (μ.prod ρ) μ) (n : ℕ) (i : Fin n) :
    let η := Measure.pi (fun _ : Fin n => μ)
    MeasurePreserving (fun z : (Fin n → A) × B => Function.update z.1 i (f (z.1 i,z.2))) (η.prod ρ) η := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let η := Measure.pi (fun _ : Fin n => μ)
    have pη : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ)))
    have split := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i
    have compose := ((split.symm.comp (mp.prod (MeasurePreserving.id η))).comp (switch μ η ρ)).comp (split.prod (MeasurePreserving.id ρ))
    convert compose using 1
    funext z
    change Function.update z.1 i (f (z.1 i,z.2))=i.insertNth (f (z.1 i,z.2)) (i.removeNth z.1)
    exact (Fin.insertNth_removeNth ..).symm

private theorem refreshed (P : Sampler M k) (l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count) :
    let μ := worldLaw P l (pre++s::post)
    let τ := Lax641446.PresentedTrials.trialLaw P (2^(endSize k l pre)) s.rate s.lower s.upper
    MeasurePreserving (fun z : World M k l (pre++s::post) × Trial M k (2^(endSize k l pre)) => changeTrial l pre s post i z.2 z.1) (μ.prod τ) μ := by
  induction pre generalizing l with
  | nil =>
    let ρ := (Lax641446.PrimaryScoreLaw.pmf P.primary).toMeasure.prod Lax641446.PrimaryScoreLaw.amplitude
    let τ := Lax641446.PresentedTrials.trialLaw P (2^l) s.rate s.lower s.upper
    let μ := batchLaw P l s
    let η := worldLaw P (nextSize k l s) post
    have pρ : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure ((Lax641446.PrimaryScoreLaw.pmf P.primary).toMeasure.prod Lax641446.PrimaryScoreLaw.amplitude))
    have pτ : IsProbabilityMeasure τ := Lax641446Proofs.PresentedForcing.trialPr P (2^l) s.rate s.lower s.upper
    have ps := (Lax641446.PresentedTrials.distribution P (2^l) s.rate s.lower s.upper).1
    have pμ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin s.count => sampleLaw P (2^l) s.rate s.lower s.upper))
    have pη : IsProbabilityMeasure η := Lax641446.ScoreHistory.probability P _ _
    have slot := (measurePreserving_fst (μ:=ρ) (ν:=τ)).prod (MeasurePreserving.id τ)
    have batch := one (sampleLaw P (2^l) s.rate s.lower s.upper) τ (fun z => (z.1.1,z.2)) slot s.count i
    exact (batch.prod (MeasurePreserving.id η)).comp (switch μ η τ)
  | cons t pre ih =>
    let μ := batchLaw P l t
    let η := worldLaw P (nextSize k l t) (pre++s::post)
    let τ := Lax641446.PresentedTrials.trialLaw P (2^(endSize k (nextSize k l t) pre)) s.rate s.lower s.upper
    have ps := (Lax641446.PresentedTrials.distribution P (2^l) t.rate t.lower t.upper).1
    have pμ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin t.count => sampleLaw P (2^l) t.rate t.lower t.upper))
    have pη : IsProbabilityMeasure η := Lax641446.ScoreHistory.probability P _ _
    have pτ : IsProbabilityMeasure τ := Lax641446Proofs.PresentedForcing.trialPr P _ _ _ _
    exact ((MeasurePreserving.id μ).prod (ih (nextSize k l t))).comp (measurePreserving_prodAssoc μ η τ)

private theorem paired {js : List Stage} (P : Sampler M k) (pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post) (i : Fin s.count) :
    let μ := Lax641446.FrozenScoreExperiment.law P 0 js
    let τ := Lax641446.PresentedTrials.trialLaw P (2^(endSize k 0 pre)) s.rate s.lower s.upper
    MeasurePreserving (Function.uncurry (change pre s post eq i)) (μ.prod τ) μ := by
  subst js
  let ρ := worldLaw P 0 (pre++s::post)
  let τ := Lax641446.PresentedTrials.trialLaw P (2^(endSize k 0 pre)) s.rate s.lower s.upper
  have p : IsProbabilityMeasure ρ := Lax641446.ScoreHistory.probability P 0 _
  have pt : IsProbabilityMeasure τ := Lax641446Proofs.PresentedForcing.trialPr P _ _ _ _
  exact ((MeasurePreserving.id ρ).prod (refreshed P 0 pre s post i)).comp (measurePreserving_prodAssoc ρ ρ τ)

/--
---
conclusion: Lax641446.RedrawnSlot.law
---
Separate the chosen coordinate from the independent batch. Discard its
trial, retain its primary pair, and insert an independent trial with the
same law. Reassociate with the preceding and following batches and the
frozen history. Each of these operations preserves the sampled law.
-/
theorem law (D : Test H M) (P : Sampler M k) (i : Fin D.count) :
    let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
    MeasurePreserving (redraw D i) (ρ.prod (payloadLaw D P)) ρ :=
  paired P D.pre D.stage D.post D.split (D.slot i)

private theorem commute (l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count)
    (d : Trial M k (2^(endSize k l pre))) (z : HalfSlot (pre++s::post) → Program b k × ℝ)
    (y : World M k l (pre++s::post)) :
    changeTrial l pre s post i d (withPrimary l (pre++s::post) z y) =
      withPrimary l (pre++s::post) z (changeTrial l pre s post i d y) := by
  induction pre generalizing l with
  | nil =>
    change (_,_) = (_,_)
    refine Prod.ext ?_ rfl
    funext j
    by_cases eq : j=i
    · subst j; simp only [changeTrial,Function.update_self]; rfl
    · simp only [changeTrial,Function.update_of_ne eq]; rfl
  | cons t pre ih => exact Prod.ext rfl (ih _ _ _ _)

private theorem joint {js : List Stage} (pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post) (i : Fin s.count)
    (x : Labels b k js) (y : Lax641446.AdjacentNoise.History M k js) (d : Trial M k (2^(endSize k 0 pre))) :
    change pre s post eq i (Lax641446.PrimaryHistories.rebuild js x y) d =
      Lax641446.PrimaryHistories.rebuild js x (change pre s post eq i y d) := by
  subst js
  exact Prod.ext rfl (commute _ _ _ _ _ _ _ _)

/--
---
conclusion: Lax641446.RedrawnSlot.conditional
---
Restoring fixed primary coordinates commutes pointwise with replacing
the auxiliary trial. Integrating a lookup after the redraw is therefore
integration against the same ordinary auxiliary law, even with the
entire primary array fixed.
-/
theorem conditional (D : Test H M) (P : Sampler M k) (i : Fin D.count) (x : Labels b k H.history)
    (f : History H M → ℝ) (mf : Measurable f) :
    let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
    (∫ z, f (redraw D i (Lax641446.PrimaryHistories.rebuild H.history x z.1,z.2)) ∂ρ.prod (payloadLaw D P)) =
      ∫ y, f (Lax641446.PrimaryHistories.rebuild H.history x y) ∂ρ := by
  have m := (Lax641446.PrimaryHistories.coupling P H.history).measurable.comp (measurable_const (a:=x) |>.prodMk measurable_id)
  have eq z : redraw D i (Lax641446.PrimaryHistories.rebuild H.history x z.1,z.2)=Lax641446.PrimaryHistories.rebuild H.history x (redraw D i z) :=
    joint D.pre D.stage D.post D.split (D.slot i) x z.1 z.2
  dsimp only
  simp only [eq]
  exact Lax641446Proofs.PrimaryPresentations.pushed (Lax641446.RedrawnSlot.law D P i) _ (mf.comp m)

private theorem slot_ext {js : List Stage} {u v : HalfSlot js} (j : u.1.val=v.1.val) (i : u.2.val=v.2.val) : u=v := by
  rcases u with ⟨j₁,i₁⟩
  rcases v with ⟨j₂,i₂⟩
  obtain rfl : j₁=j₂ := Fin.ext j
  exact congrArg (Sigma.mk j₁) (Fin.ext i)

private theorem ignored {l : ℕ} (old : Lax641446.ScoreKeys.Names b l) (pre : List Stage)
    (s : Stage) (post : List Stage) (i : Fin s.count)
    (t : Lax641446.ScorePathMenu.Tag M (2^(endSize k l pre))) (v : Fresh b k)
    (z z' : HalfSlot (pre++s::post) → Program b k × ℝ)
    (same : ∀ a, a≠position pre s post i → z a=z' a)
    (prg : (z (position pre s post i)).1=(z' (position pre s post i)).1)
    (y : World M k l (pre++s::post)) :
    let A := fun a => changeTrial l pre s post i (some t,v) (withPrimary l (pre++s::post) a y)
    after old (pre++s::post) (pre.length+1) (A z)=after old (pre++s::post) (pre.length+1) (A z') ∧
    ∀ level r, Lax641446.HistoryNoise.shift old (pre++s::post) level (A z) r=Lax641446.HistoryNoise.shift old (pre++s::post) level (A z') r := by
  induction pre generalizing l with
  | nil =>
    let q (u : Fin s.count) : HalfSlot (s::post) := ⟨0,u⟩
    let suffix (a : HalfSlot (s::post) → Program b k × ℝ) (u : HalfSlot post) := a ⟨u.1.succ,u.2⟩
    let rest := fun a => withPrimary (M:=M) (nextSize k l s) post (suffix a) y.2
    have tail : suffix z=suffix z' := funext fun u => same _ (fun h => Fin.succ_ne_zero u.1 (congrArg Sigma.fst h))
    have eqrest : rest z=rest z' := congrArg (fun a => withPrimary (M:=M) (nextSize k l s) post a y.2) tail
    let batch (a : HalfSlot (s::post) → Program b k × ℝ) : Batch M k l s := Function.update
      (fun u => (a (q u),(y.1 u).2)) i (a (q i),(some t,v))
    have other (u : Fin s.count) (ne : u≠i) : z (q u)=z' (q u) := same _ (fun e => ne (Fin.ext (congrArg (fun a : HalfSlot (s::post) => a.2.val) e)))
    have names : nextNames old (batch z)=nextNames old (batch z') := by
      apply congrArg (refine old)
      funext u
      by_cases h : u=i
      · subst u
        have p : (z (q i)).1=(z' (q i)).1 := prg
        simp only [batch,Function.update_self,questions,p]
      · simp only [batch,Function.update_of_ne h,other u h]
    have values : actual old s (batch z)=actual old s (batch z') := by
      funext w
      apply congrArg (s.scale*·)
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : u=i
      · subst u; simp [batch,trialScore,decode,Lax641446.ScorePathMenu.update]
      · simp only [batch,Function.update_of_ne h,other u h]
    refine ⟨?_,?_⟩
    · change actual old s (batch z)+after (nextNames old (batch z)) post 0 (rest z)=actual old s (batch z')+after (nextNames old (batch z')) post 0 (rest z')
      rw [values,names,eqrest]
    · intro level r
      cases level with
      | zero => rfl
      | succ h =>
        change (fun w => r.1 (cell old w)+Lax641446.HistoryNoise.shift (nextNames old (batch z)) post h (rest z) r.2 w)=
               (fun w => r.1 (cell old w)+Lax641446.HistoryNoise.shift (nextNames old (batch z')) post h (rest z') r.2 w)
        rw [names,eqrest]
  | cons a pre ih =>
    let tail := pre++s::post
    let put (u : HalfSlot tail) : HalfSlot (a::tail) := ⟨u.1.succ,u.2⟩
    let p := position pre s post i
    have key : position (a::pre) s post i=put p := rfl
    have inj : Function.Injective put := by
      intro u v e
      apply slot_ext
      · have h := congrArg (fun x : HalfSlot (a::tail) => x.1.val) e
        exact Nat.succ.inj h
      · exact congrArg (fun x : HalfSlot (a::tail) => x.2.val) e
    let za := fun u => z (put u)
    let zb := fun u => z' (put u)
    have o (u : HalfSlot tail) (n : u≠p) : za u=zb u := same _ (fun eq => n (inj (eq.trans key)))
    let bh (u : HalfSlot (a::tail) → Program b k × ℝ) : Batch M k l a := fun v => (u ⟨0,v⟩,(y.1 v).2)
    have head : bh z=bh z' := by
      funext v
      exact congrArg (fun p => (p,(y.1 v).2)) (same ⟨(0 : Fin (tail.length+1)),v⟩ (fun e => (Fin.succ_ne_zero p.1) ((congrArg Sigma.fst (e.trans key)).symm)))
    let changeTail := fun u => changeTrial (nextSize k l a) pre s post i (some t,v) (withPrimary _ tail u y.2)
    obtain ⟨values,shift⟩ := ih (nextNames old (bh z')) t za zb o prg y.2
    refine ⟨?_,?_⟩
    · change actual old a (bh z)+after (nextNames old (bh z)) tail (pre.length+1) (changeTail za)=
             actual old a (bh z')+after (nextNames old (bh z')) tail (pre.length+1) (changeTail zb)
      rw [head,values]
    · intro level r
      cases level with
      | zero => rfl
      | succ n =>
        change (fun w => r.1 (cell old w)+Lax641446.HistoryNoise.shift (nextNames old (bh z)) tail n (changeTail za) r.2 w)=
               (fun w => r.1 (cell old w)+Lax641446.HistoryNoise.shift (nextNames old (bh z')) tail n (changeTail zb) r.2 w)
        rw [head,shift n r.2]

private theorem paired_ignored {js : List Stage} (pre : List Stage) (s : Stage) (post : List Stage)
    (eq : js=pre++s::post) (i : Fin s.count) (y : Lax641446.AdjacentNoise.History M k js)
    (x x' : Labels b k js) (same : ∀ c, c≠(active pre s post eq i,true) → x c=x' c)
    (t : Lax641446.ScorePathMenu.Tag M (2^(endSize k 0 pre))) (v : Fresh b k)
    (r : Lax641446.HistoryNoise.Noise k 0 js) (level : ℕ) :
    let a := fun z => change pre s post eq i (Lax641446.PrimaryHistories.rebuild js z y) (some t,v)
    Lax641446.AdjacentNoise.score js pre.length level (a x,r)=Lax641446.AdjacentNoise.score js pre.length level (a x',r) := by
  subst js
  let js := pre++s::post
  let p := position pre s post i
  let e := halvesEquiv (halves js)
  let get := fun (a : Labels b k js) (u : Slot (halves js)) => (a (u,false),a (u,true))
  have programs (u : Slot (halves js)) : (get x u).1=(get x' u).1 := same (u,false) (fun eq => Bool.false_ne_true (congrArg Prod.snd eq))
  have both (u : Slot (halves js)) (n : u≠e (.inr p)) : get x u=get x' u :=
    Prod.ext (programs u) (same (u,true) (fun eq => n (congrArg Prod.fst eq)))
  have fr : (fun u => get x (e (.inl u)))=(fun u => get x' (e (.inl u))) :=
    funext fun u => both _ (fun eq => Sum.inl_ne_inr (e.injective eq))
  let a := fun (z : Labels b k js) u => get z (e (.inr u))
  have ht := ignored (M:=M) (k:=k) (l:=0) Fin.elim0 pre s post i t v (a x) (a x')
    (fun u ne => both _ (fun eq => ne (Sum.inr.inj (e.injective eq)))) (programs (e (.inr p))) y.2
  let bf := fun z => start 0 js (withPrimary (M:=M) 0 js (fun u => get z (e (.inl u))) y.1)
  have hf : bf x=bf x' := congrArg (fun u => start 0 js (withPrimary (M:=M) 0 js u y.1)) fr
  let w := fun z => changeTrial 0 pre s post i (some t,v) (withPrimary (M:=M) 0 js (a z) y.2)
  change (bf x+after Fin.elim0 js (pre.length+1) (w x))+Lax641446.HistoryNoise.shift Fin.elim0 js level (w x) r =
         (bf x'+after Fin.elim0 js (pre.length+1) (w x'))+Lax641446.HistoryNoise.shift Fin.elim0 js level (w x') r
  exact congrArg₂ (·+·) (congrArg₂ (·+·) hf ht.1) (ht.2 level r)

/--
---
conclusion: Lax641446.RedrawnSlot.replaced
---
Only the selected primary amplitude changes. The preceding stages and
the frozen half agree in full. A replacement uses its fresh endpoints;
the selected program and all question lists stay fixed. Later primary
scores and every noise coordinate are consequently the same.
-/
theorem replaced (D : Test H M) (i : Fin D.count) (y : History H M)
    (x x' : Labels b k H.history) (same : ∀ c, c≠(label D i,true) → x c=x' c)
    (t : Lax641446.ScorePathMenu.Tag M (2^(endSize k 0 D.pre))) (v : Fresh b k)
    (r : Lax641446.HistoryNoise.Noise k 0 H.history) (level : ℕ) :
    let a := fun z => redraw D i (Lax641446.PrimaryHistories.rebuild H.history z y,(some t,v))
    Lax641446.AdjacentNoise.score H.history D.pre.length level (a x,r)=
      Lax641446.AdjacentNoise.score H.history D.pre.length level (a x',r) :=
  paired_ignored D.pre D.stage D.post D.split (D.slot i) y x x' same t v r level


open Lax641446Proofs.ScoreErasureProduct Lax641446.FiniteWeights

private theorem sensitivity (D : Test H M) (P : Sampler M k) (sh : D.req=none) (i : Fin D.count)
    (g : Score b → Bool) (mg : Measurable g) (level : ℕ) (x x' : Labels b k H.history)
    (same : ∀ c, c≠(label D i,true) → x c=x' c) :
    ordinary D P g level x-ordinary D P g level x'=(1-D.stage.rate)*(D.value P g level i x-D.value P g level i x') := by
  let η := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let τ := payloadLaw D P
  let J := 2^(endSize k 0 D.pre)
  let R := freshLaw P (chosen (J:=J) none)
  let T := (Lax641446.PrimaryScoreLaw.pmf (Lax641446.FourCalibration.uniform (Fin J → Bool) inferInstance)).toMeasure
  have pη : IsProbabilityMeasure η := (Lax641446.FrozenScoreExperiment.bounds P 0 H.history).1
  have pτ : IsProbabilityMeasure τ := Lax641446Proofs.PresentedForcing.trialPr P _ _ _ _
  have pR : IsProbabilityMeasure R := by unfold R freshLaw; infer_instance
  have pT : IsProbabilityMeasure T := inferInstanceAs (IsProbabilityMeasure (Lax641446.PrimaryScoreLaw.pmf _).toMeasure)
  let A := Lax641446.AdjacentNoise.average (M:=M) H D.pre.length level g
  have range := Lax641446Proofs.ForcedProjections.noise_range (H:=H) P D.pre.length level g mg
  have rA : Regular A := ⟨range.1,1,fun z => (abs_of_nonneg (range.2 z).1).le.trans (range.2 z).2⟩
  let applyTrial := fun (a : Labels b k H.history) (z : History H M × Payload D) => redraw D i (Lax641446.PrimaryHistories.rebuild H.history a z.1,z.2)
  let f := fun a z => A (applyTrial a z)
  have rf (a) : Regular (f a) := by
    have m := (Lax641446.PrimaryHistories.coupling P H.history).measurable.comp (measurable_const (a:=a) |>.prodMk measurable_id)
    exact rA.comp ((Lax641446.RedrawnSlot.law D P i).measurable.comp ((m.comp measurable_fst).prodMk measurable_snd))
  let insertPayload := fun z : History H M × Fresh b k => (z.1,((none,z.2) : Payload D))
  have mk : Measurable insertPayload := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  let d := fun z => f x z-f x' z
  have rd : Regular d := (rf x).sub (rf x')
  have bound (z) : |d z|≤1 := by
    have l := range.2 (applyTrial x z)
    have r := range.2 (applyTrial x' z)
    change |A (applyTrial x z)-A (applyTrial x' z)|≤1
    change 0≤A _ ∧ A _≤1 at l r
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have ordinary_eq (a) : ordinary D P g level a=∫ z, f a z ∂η.prod τ := (Lax641446.RedrawnSlot.conditional D P i a A rA.1).symm
  have shared_eq (a) : D.value P g level i a=∫ z, f a (insertPayload z) ∂η.prod R := by
    let discard := fun z : History H M × D.Extra => (z.1,z.2.2)
    have mp : MeasurePreserving discard (η.prod (D.extraLaw P)) (η.prod R) := by
      have ex : D.extraLaw P=T.prod R := by simp only [Test.extraLaw,mode,sh,Option.elim_none]; rfl
      rw [ex]
      exact (MeasurePreserving.id η).prod (measurePreserving_snd (μ:=T) (ν:=R))
    have eq (z : History H M × D.Extra) : D.draw ((a,i),z) = applyTrial a (insertPayload (discard z)) := by
      simp only [Test.draw,Lax641446.ForcedHistory.rebuild,sh,force,applyTrial,insertPayload,discard,redraw,change]
    change (∫ y, A (D.draw ((a,i),y)) ∂η.prod (D.extraLaw P))=_
    simp only [eq]
    exact Lax641446Proofs.PrimaryPresentations.pushed mp _ ((rf a).comp mk).1
  have vanish (y : History H M) (tag : Lax641446.ScorePathMenu.Tag M J) (fresh : Fresh b _) :
      d (y,(some tag,fresh))=0 := by
    apply sub_eq_zero.mpr
    apply integral_congr_ae
    filter_upwards with r
    exact congrArg (fun v => indicator (g v)) (Lax641446.RedrawnSlot.replaced D i y x x' same tag fresh r level)
  have fiber (y : History H M) : (∫ t, d (y,t) ∂τ)=(1-D.stage.rate)*∫ v, d (insertPayload (y,v)) ∂R := by
    have eq (t : Payload D) : d (y,t)=if t.1=none then d (insertPayload (y,t.2)) else 0 := by
      rcases t with ⟨td,v⟩
      cases td with
      | none => rfl
      | some tag => simpa only [reduceCtorEq,if_false] using vanish y tag v
    rw [integral_congr_ae (Filter.Eventually.of_forall eq)]
    exact Lax641446Proofs.MarkedTrials.atTag P J D.stage.rate D.stage.lower D.stage.upper none _ ((rd.comp mk).comp (measurable_const.prodMk measurable_id)).1 (fun v => bound (insertPayload (y,v)))
  rw [ordinary_eq,ordinary_eq,shared_eq,shared_eq,←integral_sub ((rf x).integrable _) ((rf x').integrable _),
      ←integral_sub (((rf x).comp mk).integrable _) (((rf x').comp mk).integrable _)]
  change (∫ z, d z ∂η.prod τ)=(1-D.stage.rate)*∫ z, d (insertPayload z) ∂η.prod R
  rw [integral_prod _ (rd.integrable _),integral_prod _ ((rd.comp mk).integrable _),←integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fiber)

/--
---
conclusion: Lax641446.RedrawnSlot.projection
---
Compare two label arrays differing only at the distinguished amplitude.
Redraw its ordinary trial. Every replacement gives the same lookup at
the two amplitudes, so only the shared tag contributes, with its exact
probability. Integrate this identity over the two reveal splices. This
gives the ordinary amplitude projection on the full labelled exterior.
-/
theorem projection (D : Test H M) (P : Sampler M k) (sh : D.req=none) (i : Fin D.count)
    (g : Score b → Bool) (mg : Measurable g) (level : ℕ) (F : Finset (Slot (halves H.history))) :
    let μ := Lax641446.PrimaryPresentations.raw (h:=halves H.history) P.primary
    Lax641446.ScoreAmplitudeBounds.basic μ F (label D i) (ordinary D P g level)=
      fun x => (1-D.stage.rate)*Lax641446.ScoreAmplitudeBounds.basic μ F (label D i) (D.value P g level i) x := by
  let μ := Lax641446.PrimaryPresentations.raw (h:=halves H.history) P.primary
  let η := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let ρ := η.prod (D.extraLaw P)
  have pη : IsProbabilityMeasure η := (Lax641446.FrozenScoreExperiment.bounds P 0 H.history).1
  have pR : IsProbabilityMeasure (D.extraLaw P) := by unfold Test.extraLaw freshLaw; infer_instance
  have pρ : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure (η.prod (D.extraLaw P)))
  have pμ (c : Coord (halves H.history)) : IsProbabilityMeasure (μ c) := by
    rcases c with ⟨s,d⟩; cases d <;> dsimp only [μ,Lax641446.PrimaryPresentations.raw,Lax641446.PrimaryPresentations.field] <;> infer_instance
  let A := Lax641446.AdjacentNoise.average (M:=M) H D.pre.length level g
  have r := Lax641446Proofs.ForcedProjections.noise_range (H:=H) P D.pre.length level g mg
  have reg : Regular A := ⟨r.1,1,fun y => (abs_of_nonneg (r.2 y).1).le.trans (r.2 y).2⟩
  let o := ordinary D P g level
  let s := D.value P g level i
  have ro : Regular o := Lax641446Proofs.PrimaryHistories.regular_average η (reg.comp (Lax641446.PrimaryHistories.coupling P H.history).measurable)
  have full := Lax641446Proofs.PrimaryHistories.regular_average ρ (reg.comp (Lax641446.ForcedProjections.coupling D P).measurable)
  have rs : Regular s := full.comp (measurable_id.prodMk measurable_const)
  let B := Lax641446.ScoreAmplitudeBounds.background F
  let S := insert (label D i,true) B
  funext x
  let splice (S : Finset (Coord (halves H.history))) := Lax641446.ScoreMarginals.splice (X:=fun c : Coord (halves H.history) => Lax641446.PrimaryPresentations.Input (Program b k) c.2) S x
  have m (S') : Measurable (splice S') := (Lax641446Proofs.ScoreMarginals.measurable_splice S').comp (measurable_const.prodMk measurable_id)
  change ((∫ y, o (splice S y) ∂Measure.pi μ)-∫ y, o (splice B y) ∂Measure.pi μ)=
    (1-D.stage.rate)*((∫ y, s (splice S y) ∂Measure.pi μ)-∫ y, s (splice B y) ∂Measure.pi μ)
  rw [←integral_sub ((ro.comp (m S)).integrable _) ((ro.comp (m B)).integrable _),
    ←integral_sub ((rs.comp (m S)).integrable _) ((rs.comp (m B)).integrable _),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  apply sensitivity D P sh i g mg level
  intro c hc
  simp [splice,S,Lax641446.ScoreMarginals.splice,hc]


end
end Lax641446Proofs.RedrawnSlot
