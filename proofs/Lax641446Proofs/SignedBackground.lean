import Lax641446.SignedBackground
import Lax641446Proofs.ExteriorHistories
import Lax641446Proofs.ForcedDecrease

namespace Lax641446Proofs.SignedBackground
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.ScoreKeys
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.ScoreCells
open Lax641446.ForcedProjections Lax641446.ScorePathMenu Lax641446.AdaptiveSlot Lax641446.ForcedPathLaw
open Lax641446.HistoryNoise Lax641446.FiniteWeights Lax641446.PrimaryHistories Lax641446.SignedBackground
open Lax641446.CoarseBackground Lax641446.ExteriorCoordinates Lax641446.SharedLookupKernel
noncomputable section
open scoped Classical
local instance namesSpace (b a : ℕ) : MeasurableSpace (Names b a) := ⊤
local instance namesDiscrete (b a : ℕ) : DiscreteMeasurableSpace (Names b a) := ⟨fun _ => trivial⟩
variable {b k l : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

private theorem inserted (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage)
    (B : Score b) {n : ℕ} (cnt : n+1=s.count) (i : Fin (n+1)) (x : World M k l (pre++s::post))
    (r : Noise k l (pre++s::post)) (z : One M k l pre) (w : Assignment b) :
    let y := install l pre s post (i.cast cnt) z x
    let a := Lax641446.CoarseBackground.separate l pre s post (x,r)
    (B+after old (pre++s::post) (pre.length+1) y+shift old (pre++s::post) pre.length y r) w =
      (B+(deleted old pre s post 0 cnt i (x,r)).1) w + contribution old pre s post a.1 z w := by
  let a := Lax641446.CoarseBackground.separate l pre s post (x,r)
  let y := install l pre s post (i.cast cnt) z x
  have eq := Lax641446Proofs.CoarseBackground.lookup old pre s post B (y,r)
  have upd := Lax641446Proofs.ExteriorCoordinates.separate l pre s post (i.cast cnt) z x r
  change Lax641446.CoarseBackground.separate l pre s post (y,r)=(a.1,Function.update a.2 (i.cast cnt) z) at upd
  rw [upd] at eq
  dsimp only at eq
  rw [Lax641446Proofs.SharedLookupKernel.remaining cnt i (contribution old pre s post a.1) a.2 z] at eq
  refine (congrFun eq w).trans ?_
  dsimp only [deleted,background,Pi.add_apply,Pi.zero_apply]
  change (B w+_+_+_)+(contribution old pre s post a.1 z w+_) =
    (B w+((0+_+_+_)+_))+contribution old pre s post a.1 z w
  ring

private theorem at_end (old : Names b l) (p : Program b k × ℝ) (m : Mode M) (d : Fin (2^l) → Bool)
    (v : Fresh b k) (side : Bool) (w : Assignment b) :
    trialScore old (p,some (m,d,true),Lax641446.AdaptiveEndpoints.pinned side v) w =
      let ep := endpoints M m (d (cell old w)) (Lax641446.PrimitivePrograms.pairEval v.1,v.2) w
      if side then ep.2 else ep.1 := by
  rcases m with i|⟨⟨t,e⟩|e⟩
  · cases side <;> simp [trialScore,decode,update,path,sign,endpoints,Lax641446.AdaptiveEndpoints.pinned]
  · cases e <;> cases side <;> simp [trialScore,decode,update,path,sign,endpoints,Lax641446.AdaptiveEndpoints.pinned]
  · cases e <;> cases side <;> simp [trialScore,decode,update,path,sign,endpoints,Lax641446.AdaptiveEndpoints.pinned]

private theorem raw {js : List Stage} (pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    {n : ℕ} (cnt : n+1=s.count) (i : Fin (n+1)) (x : Lax641446.AdjacentNoise.History M k js) (r : Noise k 0 js)
    (m : Mode M) (d : Fin (2^(endSize k 0 pre)) → Bool) (v : Fresh b k) (side : Bool) (w : Assignment b) :
    let t := (some (m,d,true),Lax641446.AdaptiveEndpoints.pinned side v)
    let y := Lax641446.RedrawnSlot.change pre s post eq (i.cast cnt) x t
    let a := Lax641446.CoarseBackground.separate 0 pre s post (eq ▸ x.2,eq ▸ r)
    let ep := endpoints M m (d (cell (ending Fin.elim0 pre a.1.1.1) w)) (Lax641446.PrimitivePrograms.pairEval v.1,v.2) w
    Lax641446.AdjacentNoise.score js pre.length pre.length (y,r) w =
      (start 0 js x.1+(deleted Fin.elim0 pre s post 0 cnt i (eq ▸ x.2,eq ▸ r)).1) w + s.scale*(if side then ep.2 else ep.1) := by
  subst js
  let a := Lax641446.CoarseBackground.separate 0 pre s post (x.2,r)
  let o := ending Fin.elim0 pre a.1.1.1
  let p := (Lax641446.HistoryMarks.pick 0 pre s post x.2 (i.cast cnt)).1
  let t := (some (m,d,true),Lax641446.AdaptiveEndpoints.pinned side v)
  have ins := inserted Fin.elim0 pre s post (start 0 _ x.1) cnt i x.2 r (p,t) w
  have change' := Lax641446Proofs.DeletedOrientation.update_eq 0 pre s post (i.cast cnt) t x.2
  dsimp only
  change (start 0 _ x.1+after Fin.elim0 _ (pre.length+1) (Lax641446.ForcedHistory.changeTrial 0 pre s post (i.cast cnt) t x.2)+
    shift Fin.elim0 _ pre.length (Lax641446.ForcedHistory.changeTrial 0 pre s post (i.cast cnt) t x.2) r) w=_
  rw [change']
  refine ins.trans ?_
  change _+s.scale*trialScore o (p,t) w=_+s.scale*_
  rw [at_end o p m d v side w]

/--
---
conclusion: Lax641446.SignedBackground.endpoint
---
Delete the selected contribution from the coarse score with its preceding
noise fixed. Rebuilding at either endpoint adds just the selected mode's
endpoint contribution on each assignment, evaluated using the preceding
cell and the ordinary history's descriptor. Integrating the resulting
lookup over the preceding noise gives the coarse endpoint value.
-/
theorem endpoint (D : Test H M) (m : Mode M) (σ : History H M → Descriptor D) (h : Score b → Bool)
    (x : Lax641446.ForcedPathLaw.Sample D) (side : Bool) :
    Lax641446.ForcedDecrease.lookup D m σ h D.pre.length x (if side then 1 else 0)=
      ∫ r, Lax641446.SignedBackground.value D.stage.scale h m side (state D σ x.1.2 x.1.1 r) (Lax641446.PrimitivePrograms.pairEval x.2.1,x.2.2) ∂noiseLaw k 0 H.history H.radius := by
  apply integral_congr_ae
  filter_upwards with r
  apply congrArg (fun S => indicator (h S))
  funext w
  exact raw D.pre D.stage D.post D.split (population D x.1.2) ((D.slot x.1.2).cast (population D x.1.2).symm) x.1.1 r m (σ x.1.1) x.2 side w

theorem state_at_m (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (ms : Measurable σ) (i : Fin D.count) :
    Measurable (fun z : History H M × Noise k 0 H.history => state D σ i z.1 z.2) := by
  let take := fun z : History H M × Noise k 0 H.history =>
    ((D.split ▸ z.1.2,D.split ▸ z.2) : World M k 0 (D.pre++D.stage::D.post) × Noise k 0 (D.pre++D.stage::D.post))
  let parts := Lax641446.CoarseBackground.separate (M:=M) (k:=k) 0 D.pre D.stage D.post
  have times : ∀ t, 0<H.radius t := fun t => ((Lax641446Proofs.FundedHistory.stages H).2.2.2 t).1
  have mt : Measurable take := (Lax641446Proofs.SharedLookupKernel.cast_law P _ _ D.split H.radius).measurable.comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have mp : Measurable parts := (Lax641446Proofs.CoarseBackground.independent P 0 D.pre D.stage D.post H.radius times).measurable
  have mm := (Lax641446Proofs.CoarseBackground.marginal P Fin.elim0 D.pre D.stage D.post 0 H.radius times (D.stage.count-1)
    (population D i) ((D.slot i).cast (population D i).symm)).measurable
  have old : Measurable (fun z => ending Fin.elim0 D.pre (parts (take z)).1.1.1) :=
    (Lax641446Proofs.CumulativeComparison.end_m (M:=M) (k:=k) Fin.elim0 D.pre).comp
      (measurable_fst.comp (measurable_fst.comp (measurable_fst.comp (mp.comp mt))))
  have frozen := (Lax641446Proofs.ScoreHistory.demand_marginal P 0 H.history).measurable
  refine (Measurable.add (frozen.comp (measurable_fst.comp measurable_fst)) (measurable_fst.comp (mm.comp mt))).prodMk ?_
  apply measurable_pi_lambda
  intro w
  let read := fun p : Descriptor D × Names b (endSize k 0 D.pre) => p.1 (cell p.2 w)
  exact (measurable_of_finite read).comp ((ms.comp measurable_fst).prodMk old)

theorem state_m (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (ms : Measurable σ) :
    Measurable (fun z : (History H M × Fin D.count) × Noise k 0 H.history => state D σ z.1.2 z.1.1 z.2) := by
  let f := fun (i : Fin D.count) (z : History H M × Noise k 0 H.history) => state D σ i z.1 z.2
  have m : Measurable (Function.uncurry f) := measurable_from_prod_countable_right (state_at_m D P σ ms)
  exact m.comp ((measurable_snd.comp measurable_fst).prodMk ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

private theorem add_frozen (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage)
    (B : Score b) {n : ℕ} (cnt : n+1=s.count) (i : Fin (n+1))
    (z : World M k l (pre++s::post) × Noise k l (pre++s::post)) :
    B+(deleted old pre s post 0 cnt i z).1=(deleted old pre s post B cnt i z).1 := by
  funext w
  dsimp only [deleted,background,Pi.add_apply,Pi.zero_apply]
  ring

private theorem common_marginal {I A B : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace A] [MeasurableSpace B] (π : Measure I) (μ : Measure A) (η : Measure B)
    [IsProbabilityMeasure π] [IsProbabilityMeasure μ] (f : I → A → B) (ok : ∀ i, MeasurePreserving (f i) μ η) :
    MeasurePreserving (Function.uncurry f) (π.prod μ) η := by
  have m : Measurable (Function.uncurry f) := measurable_from_prod_countable_right fun i => (ok i).measurable
  refine ⟨m,?_⟩
  ext T hT
  rw [Measure.map_apply m hT,Measure.prod_apply (m hT)]
  change (∫⁻ i, μ (f i ⁻¹' T) ∂π)=η T
  have eq (i) : μ (f i ⁻¹' T)=η T := (Measure.map_apply (ok i).measurable hT).symm.trans (congrArg (fun q : Measure B => q T) (ok i).map_eq)
  simp [eq]

/--
---
conclusion: Lax641446.SignedBackground.marginal
---
Condition on the exterior and the tested slot. The frozen score is then
fixed, the active world has its ordinary law and the smoothing noise is
independent. Deleting that slot therefore gives the common score law.
Forgetting the sign preserves this marginal at every slot and hence at
a uniform tested slot as well.
-/
theorem marginal (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (ms : Measurable σ)
    (x : Labels b k H.history) :
    IsProbabilityMeasure (Lax641446.SignedBackground.kernel D P σ x) ∧ MeasurePreserving Prod.fst (Lax641446.SignedBackground.kernel D P σ x) (Lax641446.SharedLookupKernel.backgroundLaw D P x) := by
  let μ := Lax641446.ExteriorHistories.law H P x
  let τ := noiseLaw k 0 H.history H.radius
  let κ := backgroundLaw D P x
  let B := frozenScore H.history x
  let Ψ := fun (i : Fin D.count) (z : History H M × Noise k 0 H.history) => (state D σ i z.1 z.2).1
  obtain ⟨pμ,active,freeze⟩ := Lax641446Proofs.ExteriorHistories.history H P x
  have mupr : IsProbabilityMeasure μ := pμ
  have times : ∀ t, 0<H.radius t := fun t => ((Lax641446Proofs.FundedHistory.stages H).2.2.2 t).1
  have pτ : IsProbabilityMeasure τ := (Lax641446Proofs.HistoryNoise.support (M:=M) k 0 H.history H.radius times).1
  have pi : IsProbabilityMeasure D.indexLaw := by unfold Test.indexLaw; infer_instance
  have slot : IsProbabilityMeasure (slotLaw P 0 D.pre D.stage) := (Lax641446Proofs.PresentedTrials.distribution P _ _ _ _).1
  have pκ : IsProbabilityMeasure κ := Lax641446Proofs.CoarseBackground.kernel_probability P Fin.elim0 D.pre D.stage D.post B H.radius times (D.stage.count-1)
  have proj := (Lax641446Proofs.SharedLookupKernel.cast_law P _ _ D.split H.radius).comp (active.prod (MeasurePreserving.id τ))
  have at_i (i : Fin D.count) : MeasurePreserving (Ψ i) (μ.prod τ) κ := by
    let cnt := population D i
    let id := (D.slot i).cast cnt.symm
    let F := fun z : History H M × Noise k 0 H.history => (deleted Fin.elim0 D.pre D.stage D.post B cnt id (D.split ▸ z.1.2,D.split ▸ z.2)).1
    have del := Lax641446Proofs.CoarseBackground.marginal P Fin.elim0 D.pre D.stage D.post B H.radius times (D.stage.count-1) cnt id
    have mp : MeasurePreserving F (μ.prod τ) κ :=
      (measurePreserving_fst (μ:=κ) (ν:=slotLaw P 0 D.pre D.stage)).comp (del.comp proj)
    have agree (z : History H M × Noise k 0 H.history) (hz : start 0 H.history z.1.1=B) : Ψ i z=F z := by
      let input : World M k 0 (D.pre++D.stage::D.post) × Noise k 0 (D.pre++D.stage::D.post) := (D.split ▸ z.1.2,D.split ▸ z.2)
      have e := add_frozen Fin.elim0 D.pre D.stage D.post B cnt id input
      exact (congrArg (·+(deleted Fin.elim0 D.pre D.stage D.post 0 cnt id input).1) hz).trans e
    have ae : Ψ i =ᵐ[μ.prod τ] F :=
      ((Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=τ)).ae freeze).mono agree
    exact ⟨measurable_fst.comp (state_at_m D P σ ms i),(Measure.map_congr ae).trans mp.map_eq⟩
  have perm := (measurePreserving_prodAssoc D.indexLaw μ τ).comp ((Measure.measurePreserving_swap (μ:=μ) (ν:=D.indexLaw)).prod (MeasurePreserving.id τ))
  have combined := (common_marginal D.indexLaw (μ.prod τ) κ Ψ at_i).comp perm
  have ss := state_m D P σ ms
  refine ⟨Measure.isProbabilityMeasure_map ss.aemeasurable,⟨measurable_fst,?_⟩⟩
  rw [Lax641446.SignedBackground.kernel,Measure.map_map measurable_fst ss]
  exact combined.map_eq

end
end Lax641446Proofs.SignedBackground
