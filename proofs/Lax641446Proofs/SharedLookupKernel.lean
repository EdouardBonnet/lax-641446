import Lax641446.SharedLookupKernel
import Lax641446Proofs.ExteriorCoordinates
import Lax641446Proofs.SelectedStage

namespace Lax641446Proofs.SharedLookupKernel
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.HistoryNoise
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.PresentedTrials
open Lax641446.PrimaryHistories Lax641446.ForcedProjections Lax641446.ScoreCapture Lax641446.FormulaCapture
open Lax641446.ScoreMarginals Lax641446.SharedStages Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.ExteriorCoordinates Lax641446.FiniteWeights Lax641446.SharedLookupKernel
open Lax641446.CoarseBackground Lax641446.PrimaryPresentations Lax641446.DeletedBackgrounds
open Lax641446Proofs.ScoreErasureProduct
open scoped Classical
noncomputable section
variable {b k l : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

private instance rawPr (P : Sampler M k) (js : List Stage) (c : Coord (halves js)) : IsProbabilityMeasure (raw P.primary c) := by
  rcases c with ⟨i,d⟩; cases d <;> dsimp only [raw,field] <;> infer_instance

private theorem remaining {n N : ℕ} {Y A : Type} [AddCommMonoid A] (cnt : n+1=N) (i : Fin (n+1))
    (f : Y → A) (x : Fin N → Y) (v : Y) :
    (∑ j, f (Function.update x (i.cast cnt) v j))=f v+∑ j : Fin n, f (x ((i.succAbove j).cast cnt)) := by
  subst N
  rw [Fin.sum_univ_succAbove _ i]
  simp [Fin.succAbove_ne]

private theorem installed (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage)
    (B : Score b) (n : ℕ) (cnt : n+1=s.count) (i : Fin (n+1)) (x : World M k l (pre++s::post))
    (noise : Noise k l (pre++s::post)) (p : Program b k) (a : ℝ) (v : Fresh b k) :
    let y := install l pre s post (i.cast cnt) ((p,a),(none,v)) x
    B+after old (pre++s::post) (pre.length+1) y+shift old (pre++s::post) pre.length y noise =
      translate s.scale a p.eval (deleted old pre s post B cnt i (x,noise)).1 := by
  let data : One M k l pre := ((p,a),(none,v))
  let parts := Lax641446.CoarseBackground.separate l pre s post (x,noise)
  let y := install l pre s post (i.cast cnt) data x
  have link := Lax641446Proofs.CoarseBackground.lookup old pre s post B (y,noise)
  have update := Lax641446Proofs.ExteriorCoordinates.separate l pre s post (i.cast cnt) data x noise
  change Lax641446.CoarseBackground.separate l pre s post (y,noise)=(parts.1,Function.update parts.2 (i.cast cnt) data) at update
  rw [update] at link
  dsimp only at link
  rw [remaining cnt i (contribution old pre s post parts.1) parts.2 data] at link
  refine link.trans ?_
  funext w
  change background old pre s post B parts.1 w +
    (contribution old pre s post parts.1 data w+(∑ j : Fin n, contribution old pre s post parts.1 (parts.2 ((i.succAbove j).cast cnt))) w) =
    (background old pre s post B parts.1 w+(∑ j : Fin n, contribution old pre s post parts.1 (parts.2 ((i.succAbove j).cast cnt))) w)+s.scale*a*indicator (p.eval w)
  simp only [contribution,data,trialScore,decode,Lax641446.ScorePathMenu.update]
  ring

private theorem point {js : List Stage} (pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    (n : ℕ) (cnt : n+1=s.count) (i : Fin (n+1)) (x : Lax641446.FrozenScoreExperiment.Sample M k 0 js)
    (B : Score b) (active : World M k 0 js) (r : Noise k 0 js) (p : Program b k) (a : ℝ) (v : Fresh b k)
    (frozen : start 0 js x.1=B) (live : (eq ▸ x.2)=install 0 pre s post (i.cast cnt) ((p,a),(none,v)) (eq ▸ active)) :
    Lax641446.AdjacentNoise.score js pre.length pre.length (x,r) =
      translate s.scale a p.eval (deleted Fin.elim0 pre s post B cnt i (eq ▸ active,eq ▸ r)).1 := by
  subst js
  change x.2=install 0 pre s post (i.cast cnt) ((p,a),(none,v)) active at live
  change start 0 _ x.1+after Fin.elim0 _ (pre.length+1) x.2+shift Fin.elim0 _ pre.length x.2 r=_
  rw [frozen,live]
  exact installed Fin.elim0 pre s post B n cnt i active r p a v

private theorem cast_law (P : Sampler M k) (js ls : List Stage) (eq : js=ls) (ξ : ℕ → ℝ) :
    MeasurePreserving (fun z : World M k 0 js × Noise k 0 js => ((eq ▸ z.1,eq ▸ z.2) : World M k 0 ls × Noise k 0 ls))
      ((worldLaw P 0 js).prod (noiseLaw k 0 js ξ)) ((worldLaw P 0 ls).prod (noiseLaw k 0 ls ξ)) := by
  subst ls; exact MeasurePreserving.id _

private theorem translate_m (s a : ℝ) (r : Predicate b) : Measurable (translate s a r) :=
  measurable_pi_lambda _ fun w => (measurable_pi_apply w).add measurable_const

theorem value_frozen (D : Test H M) (P : Sampler M k) (h : Score b → Bool) (x y : Labels b k H.history)
    (same : frozenScore H.history x=frozenScore H.history y) (r : Predicate b) (a : ℝ) :
    value D P h x r a=value D P h y r a := by simp only [Lax641446.SharedLookupKernel.value,backgroundLaw,same]

theorem same_frozen (x y : Labels b k H.history)
    (same : ∀ u∈exterior H.history, ∀ d, x (u,d)=y (u,d)) : frozenScore H.history x=frozenScore H.history y := by
  funext w
  exact Finset.sum_congr rfl fun i _ => by simp only [same _ (Lax641446Proofs.SharedStages.frozen_left H.history i)]

/--
---
conclusion: Lax641446.SharedLookupKernel.fixed
---
Restore the exterior and the distinguished primary pair. The coarse
noise omits the partition of the current slot. Its contribution is
the evaluated primary predicate times its prescribed amplitude, while
the other contributions have the ordinary deleted-score law. Integrate
over that law and the unused auxiliary trial variables.
-/
theorem fixed (D : Test H M) (P : Sampler M k) (sh : D.req=none) (i : Fin D.count) (h : Score b → Bool)
    (mh : Measurable h) (x : Labels b k H.history) :
    let j := Lax641446.RedrawnSlot.label D i
    reveal (raw P.primary) (both (exterior H.history) j) (D.value P h D.pre.length i) x=
      value D P h x (x (j,false)).eval (x (j,true)) := by
  let js := H.history
  let l := Lax641446.RedrawnSlot.label D i
  let n := D.stage.count-1
  have cnt : n+1=D.stage.count := by have hi := (D.slot i).isLt; dsimp only [n]; omega
  let id := (D.slot i).cast cnt.symm
  let B := frozenScore js x
  let t := D.stage
  let p := x (l,false)
  let a := x (l,true)
  let f := fun score => indicator (h (translate t.scale a p.eval score))
  let η := Measure.pi (raw (h:=halves js) P.primary)
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 js
  let τ := noiseLaw k 0 js H.radius
  let κ := backgroundLaw D P x
  have pp : IsProbabilityMeasure (worldLaw P 0 js) := Lax641446Proofs.ScoreHistory.probability P 0 js
  have pρ : IsProbabilityMeasure ρ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 js).1
  have pη : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure (Measure.pi (raw (h:=halves js) P.primary)))
  have px : IsProbabilityMeasure (D.extraLaw P) := by unfold Test.extraLaw freshLaw; infer_instance
  have all : ∀ t, 0<H.radius t := fun i => ((Lax641446Proofs.FundedHistory.stages H).2.2.2 i).1
  have pτ : IsProbabilityMeasure τ := (Lax641446Proofs.HistoryNoise.support (M:=M) k 0 js H.radius all).1
  have slot : IsProbabilityMeasure (slotLaw P 0 D.pre D.stage) := (Lax641446Proofs.PresentedTrials.distribution P _ _ _ _).1
  have pκ : IsProbabilityMeasure κ := Lax641446Proofs.CoarseBackground.kernel_probability P Fin.elim0 D.pre D.stage D.post B H.radius all n
  let restore := fun z : Labels b k js × History H M => (Lax641446.PrimaryHistories.rebuild js z.1 z.2).2
  have restored : MeasurePreserving restore (η.prod ρ) (worldLaw P 0 js) :=
    measurePreserving_snd.comp (Lax641446Proofs.PrimaryHistories.coupling P js)
  have split : js=D.pre++D.stage::D.post := D.split
  let out := fun z : (Labels b k js × History H M) × Noise k 0 js =>
    (deleted Fin.elim0 D.pre D.stage D.post B cnt id (split ▸ restore z.1,split ▸ z.2)).1
  have del := Lax641446Proofs.CoarseBackground.marginal P Fin.elim0 D.pre D.stage D.post B H.radius all n cnt id
  have kmap : MeasurePreserving out ((η.prod ρ).prod τ) κ :=
    (measurePreserving_fst (μ:=κ) (ν:=slotLaw P 0 D.pre D.stage)).comp
      (del.comp ((cast_law P js _ D.split H.radius).comp (restored.prod (MeasurePreserving.id τ))))
  have rf : Regular f := Lax641446Proofs.PrimaryHistories.boolean_regular _ (mh.comp (translate_m t.scale a p.eval))
  let G := fun z => f (out z)
  have rg : Regular G := rf.comp kmap.measurable
  let R := both (exterior js) l
  have recover (y : Labels b k js) (z : History H M × D.Extra) (r : Noise k 0 js) :
      indicator (h (Lax641446.AdjacentNoise.score js D.pre.length D.pre.length (D.draw ((splice R x y,i),z),r)))=G ((y,z.1),r) := by
    obtain ⟨frozen,live⟩ := Lax641446Proofs.ExteriorCoordinates.coordinates D i x y z
    simp only [sh,Lax641446.ForcedHistory.force] at live
    apply congrArg (fun v => indicator (h v))
    apply point D.pre t D.post D.split n cnt id _ B (restore (y,z.1)) r p a z.2.2 frozen
    exact live
  let av := fun (z : Labels b k js × History H M) => ∫ r, G (z,r) ∂τ
  have rav : Regular av := Lax641446Proofs.PrimaryHistories.regular_average τ rg
  have inner (y : Labels b k js) : D.value P h D.pre.length i (splice R x y)=∫ z, av (y,z) ∂ρ := by
    change (∫ z, (∫ r, indicator (h (Lax641446.AdjacentNoise.score js D.pre.length D.pre.length
      (D.draw ((splice R x y,i),z),r))) ∂τ) ∂ρ.prod (D.extraLaw P))=_
    simp only [recover]
    simpa only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using
      integral_fun_fst (μ:=ρ) (ν:=D.extraLaw P) (fun z => av (y,z))
  change (∫ y, D.value P h D.pre.length i (splice R x y) ∂η)=∫ B, f B ∂κ
  simp only [inner]
  rw [←integral_prod av (rav.integrable _)]
  change (∫ z, ∫ r, G (z,r) ∂τ ∂η.prod ρ)=_
  rw [←integral_prod G (rg.integrable _)]
  exact Lax641446Proofs.PrimaryPresentations.pushed kmap f rf.1

/--
---
conclusion: Lax641446.SharedLookupKernel.common
---
By the tower identity the projected centered component is the
conditional lookup with the primary pair fixed minus its average over
the primary amplitude. Resampling that one coordinate leaves the frozen
score and the selected program fixed. Substituting the deleted-score
integral in both terms gives the same response function at every slot.
-/
theorem common (D : Family H M) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h) (j : Fin U.stages)
    (i : Fin (D.test j).count) (x : Labels b k H.history) :
    let s := D.slot ⟨j,i⟩
    Lax641446.SelectedStage.coarse D P h j i x=response (D.test j) P h x (x (s,false)).eval (x (s,true)) := by
  let t := D.test j
  let l := D.slot ⟨j,i⟩
  let c := (l,true)
  let fr := exterior H.history
  let S := both fr l
  let R := Finset.univ.erase c
  let μ := raw (h:=halves H.history) P.primary
  let η := Measure.pi μ
  let V := t.value P h t.pre.length i
  let J := reveal μ S V
  let p := x (l,false)
  have rn := Lax641446Proofs.ForcedProjections.noise_range (H:=H) P t.pre.length t.pre.length h mh
  have reg : Regular (Lax641446.AdjacentNoise.average (M:=M) H t.pre.length t.pre.length h) :=
    ⟨rn.1,1,fun x => (abs_of_nonneg (rn.2 x).1).le.trans (rn.2 x).2⟩
  let ρ := (Lax641446.FrozenScoreExperiment.law P 0 H.history).prod (t.extraLaw P)
  have ph := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  have pe : IsProbabilityMeasure (t.extraLaw P) := by unfold Test.extraLaw freshLaw; infer_instance
  have pρ : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure ((Lax641446.FrozenScoreExperiment.law P 0 H.history).prod (t.extraLaw P)))
  have rv : Regular V := (Lax641446Proofs.PrimaryHistories.regular_average ρ (reg.comp (Lax641446Proofs.ForcedProjections.coupling t P).measurable)).comp (measurable_id.prodMk measurable_const)
  have rj : Regular J := Lax641446Proofs.ScoreMarginals.regular_reveal μ S rv
  have live : l∉fr := by
    change Lax641446.RedrawnSlot.label (D.test j) i∉fr
    rw [D.labels ⟨j,i⟩]
    exact Lax641446Proofs.ExteriorCoordinates.outside_frozen H.history (D.indices ⟨j,i⟩)
  have apart : c∉present fr l := by simp [c,present,live]
  have inter : R∩S=present fr l := by
    ext d
    by_cases eq : d=c
    · subst d; simp [R,apart]
    · simp [R,S,both,eq,show d≠(l,true) from eq]
  let put (a : ℝ) := Function.update x c a
  have update (y : Labels b k H.history) : splice R x y=put (y c) := by
    funext d
    by_cases eq : d=c
    · subst d; simp [R,put,splice]
    · simp [R,put,splice,eq]
  have tower := congrFun (Lax641446Proofs.ScoreMarginals.commute μ R S V rv.1 rv.2.choose rv.2.choose_spec) x
  rw [inter] at tower
  have averaged : reveal μ (present fr l) V x=∫ u, J (put u) ∂Lax641446.PrimaryScoreLaw.amplitude := by
    rw [←tower]
    change (∫ y, J (splice R x y) ∂η)=_
    simp only [update]
    exact Lax641446Proofs.PrimaryPresentations.pushed (measurePreserving_eval μ c) (fun u => J (put u)) (rj.1.comp (measurable_update x (a:=c)))
  have same (u : ℝ) : frozenScore H.history (put u)=frozenScore H.history x := by
    apply same_frozen (H:=H)
    intro a ha d
    have ne : (a,d)≠c := by
      intro e
      have al : a=l := congrArg Prod.fst e
      exact live (al ▸ ha)
    exact Function.update_of_ne ne ..
  have kernel (u) : J (put u)=value t P h x p.eval u := by
    have fixed' := fixed t P (D.shared j) i h mh (put u)
    have program : (put u) (l,false)=p := Function.update_of_ne (fun eq => Bool.false_ne_true (congrArg Prod.snd eq)) ..
    have amplitude : (put u) (l,true)=u := Function.update_self ..
    change J (put u)=value t P h (put u) ((put u) (l,false)).eval ((put u) (l,true)) at fixed'
    rw [program,amplitude,value_frozen t P h (put u) x (same u)] at fixed'
    exact fixed'
  have both_eq : J x=value t P h x p.eval (x c) := fixed t P (D.shared j) i h mh x
  have centered := Lax641446Proofs.ScoreAmplitudeBounds.tower μ fr l V rv.1 rv.2.choose rv.2.choose_spec x
  change reveal μ S (Lax641446.ScoreAmplitudeBounds.basic μ fr l V) x=J x-reveal μ (present fr l) V x at centered
  rw [both_eq,averaged] at centered
  simp only [kernel] at centered
  exact congrArg (·/t.stage.scale) centered

end
end Lax641446Proofs.SharedLookupKernel
