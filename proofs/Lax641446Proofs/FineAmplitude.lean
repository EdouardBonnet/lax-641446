import Lax641446.FineAmplitude
import Lax641446Proofs.SharedConditioning

namespace Lax641446Proofs.FineAmplitude
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.PrimaryHistories Lax641446.SharedConditioning
open Lax641446.ScoreCapture Lax641446.ScoreAmplitudeBounds Lax641446.PrimaryPresentations Lax641446.FormulaCapture
open Lax641446.SharedSlotPath Lax641446.ScoreCells Lax641446.FineAmplitude Lax641446.ScoreMarginals
open Lax641446.AmplitudeVariation Lax641446Proofs.ScoreErasureProduct
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

private instance historyPr (P : Sampler M k) : IsProbabilityMeasure (Lax641446.FrozenScoreExperiment.law P 0 H.history) :=
  (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1

private instance extraPr (D : Test H M) (P : Sampler M k) : IsProbabilityMeasure (D.extraLaw P) := by
  unfold Test.extraLaw Lax641446.PresentedTrials.freshLaw; infer_instance

private instance primaryPr (P : Sampler M k) (js : List Stage) (c : Coord (halves js)) : IsProbabilityMeasure (raw P.primary c) := by
  rcases c with ⟨u,d⟩; cases d <;> dsimp only [raw,field] <;> infer_instance

theorem weighted_regular (D : Test H M) (P : Sampler M k) (i : Fin D.count) (h : Score b → Bool) (mh : Measurable h) :
    Regular (weighted D i h) := by
  obtain ⟨m,C,bd⟩ := Lax641446Proofs.AmplitudeVariation.mass_regular D P i h mh
  have tag_m : MeasurableSet {y : History H M | (sample D i y).2.1=none} :=
    measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (Lax641446Proofs.AmplitudeVariation.sample_m D P i))) measurable_const
  exact ⟨Measurable.ite tag_m m measurable_const,|C|,fun x => by
    by_cases yes : (sample D i x).2.1=none <;> simp [weighted,tagged,yes,(bd x).trans (le_abs_self C)]⟩

theorem weighted_nonneg (D : Test H M) (i : Fin D.count) (h : Score b → Bool) (x : History H M) : 0≤weighted D i h x := by
  unfold weighted tagged
  split
  · exact Lax641446Proofs.AmplitudeVariation.mass_nonneg ..
  · exact le_rfl

theorem ordinary_regular (D : Test H M) (P : Sampler M k) (i : Fin D.count) (h : Score b → Bool) (mh : Measurable h) :
    Regular (ordinaryMass D P i h) :=
  Lax641446Proofs.PrimaryHistories.regular_average _ ((weighted_regular D P i h mh).comp (Lax641446Proofs.PrimaryHistories.coupling P H.history).measurable)

/--
---
conclusion: Lax641446.FineAmplitude.endpoints
---
Apply the amplitude oscillation estimate to each forced history and
integrate over its auxiliary data. Change the order of the two
integrals. For each new amplitude, conditioning the ordinary history
on the shared tag recovers its exact contribution to the gradient mass.
-/
theorem endpoints (D : Test H M) (P : Sampler M k) (sh : D.req=none) (i : Fin D.count) (h : Score b → Bool)
    (mh : Measurable h) (x : Labels b k H.history) (a b' : ℝ) (ha : |a|≤1) (hb : |b'|≤1) :
    let V := D.value P h (D.pre.length+1) i
    (1-D.stage.rate) * |V (put D i x a)-V (put D i x b')| ≤
      4 * |D.stage.scale| * ∫ u, ordinaryMass D P i h (put D i x u) ∂Lax641446.PrimaryScoreLaw.amplitude := by
  let ρ := (Lax641446.FrozenScoreExperiment.law P 0 H.history).prod (D.extraLaw P)
  have pρ : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure ((Lax641446.FrozenScoreExperiment.law P 0 H.history).prod (D.extraLaw P)))
  let ampLaw := Lax641446.PrimaryScoreLaw.amplitude
  let c := 4 * |D.stage.scale|
  let r := 1-D.stage.rate
  have hr : 0≤r := sub_nonneg.mpr D.stage.upper
  let t := D.pre.length+1
  let X := fun (z : History H M × D.Extra) (u : ℝ) => D.draw ((put D i x u,i),z)
  let A := Lax641446.AdjacentNoise.average (M:=M) H D.pre.length t h
  let G := mass D i h
  have aR := Lax641446Proofs.ForcedProjections.noise_range (H:=H) P D.pre.length t h mh
  have ra : Regular A := ⟨aR.1,1,fun y => (abs_of_nonneg (aR.2 y).1).le.trans (aR.2 y).2⟩
  have rg : Regular G := Lax641446Proofs.AmplitudeVariation.mass_regular D P i h mh
  have mx : Measurable (Function.uncurry X) := by
    have mp : Measurable (put D i x) := measurable_update x (a:=(Lax641446.RedrawnSlot.label D i,true))
    exact (Lax641446Proofs.ForcedProjections.coupling D P).measurable.comp (((mp.comp measurable_snd).prodMk measurable_const).prodMk measurable_fst)
  have mv u : Measurable (fun z => X z u) := mx.comp (measurable_id.prodMk measurable_const)
  let d := fun z => A (X z a)-A (X z b')
  have rd : Regular d := (ra.comp (mv a)).sub (ra.comp (mv b'))
  let Y := fun z : (History H M × D.Extra) × ℝ => G (X z.1 z.2)
  have ry : Regular Y := rg.comp mx
  have each (z) : |d z|≤c*∫ u, Y (z,u) ∂ampLaw := by
    have draw u : X z u=curve D i (D.draw ((x,i),z)) u := Lax641446Proofs.SharedConditioning.amplitude D i x z u
    simpa only [d,Y,draw] using (Lax641446Proofs.AmplitudeVariation.oscillation D P i (D.draw ((x,i),z))
      (Lax641446Proofs.SharedConditioning.sample_draw D sh i x z) h mh a b' ha hb)
  have scaled := (abs_integral_le_integral_abs (f:=d) (μ:=ρ)).trans (integral_mono (rd.integrable ρ).abs
    ((Lax641446Proofs.PrimaryHistories.regular_average ampLaw ry).scale c |>.integrable ρ) each)
  rw [integral_const_mul,integral_integral_swap (ry.integrable (ρ.prod ampLaw))] at scaled
  have bd := mul_le_mul_of_nonneg_left scaled hr
  obtain ⟨C,cap⟩ := rg.2
  have eq u : ordinaryMass D P i h (put D i x u)=r*∫ z, Y (z,u) ∂ρ :=
    Lax641446Proofs.SharedConditioning.expectation D P sh i (put D i x u) G rg.1 C cap
  dsimp only
  change r * |(∫ z, A (X z a) ∂ρ)-∫ z, A (X z b') ∂ρ| ≤ c*∫ u, ordinaryMass D P i h (put D i x u) ∂ampLaw
  rw [←integral_sub ((ra.comp (mv a)).integrable ρ) ((ra.comp (mv b')).integrable ρ)]
  simp_rw [eq]
  rw [integral_const_mul,mul_left_comm]
  exact bd

/--
---
conclusion: Lax641446.FineAmplitude.component
---
Write the centered component as the integral of the difference between
two label splices. They differ only at the distinguished amplitude.
A fresh draw of this coordinate preserves the conditional product law.
Integrate the endpoint bound and average back onto the revealed background.
-/
theorem component (D : Test H M) (P : Sampler M k) (sh : D.req=none) (i : Fin D.count) (h : Score b → Bool)
    (mh : Measurable h) (F : Finset (Slot (halves H.history))) (x : Labels b k H.history)
    (support : |x (Lax641446.RedrawnSlot.label D i,true)|≤1) :
    let v := D.value P h (D.pre.length+1) i
    (1-D.stage.rate) * |basic (raw P.primary) F (Lax641446.RedrawnSlot.label D i) v x| ≤
      4 * |D.stage.scale| * Lax641446.GradientEnvelope.conditional H P (background F) (weighted D i h) x := by
  let μ := raw (h:=halves H.history) P.primary
  let η := Measure.pi μ
  let ρ := (Lax641446.FrozenScoreExperiment.law P 0 H.history).prod (D.extraLaw P)
  have pρ : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure ((Lax641446.FrozenScoreExperiment.law P 0 H.history).prod (D.extraLaw P)))
  let S := background F
  let c := (Lax641446.RedrawnSlot.label D i,true)
  let R := Finset.univ.erase c
  let q := 4 * |D.stage.scale|
  let r := 1-D.stage.rate
  have hr : 0≤r := sub_nonneg.mpr D.stage.upper
  have hq : 0≤q := mul_nonneg (by norm_num) (abs_nonneg _)
  let V := D.value P h (D.pre.length+1) i
  let G := ordinaryMass D P i h
  have rv : Regular V := by
    have nr := Lax641446Proofs.ForcedProjections.noise_range (H:=H) P D.pre.length (D.pre.length+1) h mh
    have a : Regular (Lax641446.AdjacentNoise.average (M:=M) H D.pre.length (D.pre.length+1) h) :=
      ⟨nr.1,1,fun y => (abs_of_nonneg (nr.2 y).1).le.trans (nr.2 y).2⟩
    exact (Lax641446Proofs.PrimaryHistories.regular_average ρ (a.comp (Lax641446Proofs.ForcedProjections.coupling D P).measurable)).comp (measurable_id.prodMk measurable_const)
  have rg : Regular G := ordinary_regular D P i h mh
  let v := fun (T : Finset (Coord (halves H.history))) => splice (X:=fun i => Input (Program b k) i.2) T x
  have mv T : Measurable (v T) := (Lax641446Proofs.ScoreMarginals.measurable_splice T).comp (measurable_const.prodMk measurable_id)
  have ev := measurePreserving_eval μ c
  have supported : ∀ᵐ y ∂η, |y c|≤1 := ev.quasiMeasurePreserving.ae Lax641446Proofs.PrimaryScoreLaw.amplitude_support
  dsimp only
  change r * |reveal μ (insert c S) V x-reveal μ S V x|≤q*reveal μ S G x
  by_cases fixed : c∈S
  · rw [Finset.insert_eq_of_mem fixed,sub_self,abs_zero,mul_zero]
    exact mul_nonneg hq (integral_nonneg fun y => integral_nonneg fun z => weighted_nonneg D i h _)
  have assoc (y : Labels b k H.history) : v (insert c S) y=put D i (v S y) (x c) := by
    funext t
    by_cases ht : t=c
    · subst t; simp [put,v,splice,c]
    · simp [put,v,splice,show t≠(Lax641446.RedrawnSlot.label D i,true) from ht,ht]
  have base (y : Labels b k H.history) : v S y=put D i (v S y) (y c) := by
    funext t
    by_cases ht : t=c
    · subst t; simp [put,v,splice,c,show (Lax641446.RedrawnSlot.label D i,true)∉S from fixed]
    · simp [put,show t≠(Lax641446.RedrawnSlot.label D i,true) from ht]
  have erase (z : Labels b k H.history) :
      (∫ u, G (put D i z u) ∂Lax641446.PrimaryScoreLaw.amplitude)=reveal μ R G z := by
    have eq (y : Labels b k H.history) : splice R z y=put D i z (y c) := by
      funext t
      by_cases ht : t=c
      · subst t; simp [put,splice,R,c]
      · simp [put,splice,R,show t≠(Lax641446.RedrawnSlot.label D i,true) from ht,ht]
    change _=∫ y, G (splice R z y) ∂η
    simp only [eq]
    exact (Lax641446Proofs.PrimaryPresentations.pushed ev (fun u => G (put D i z u)) (rg.1.comp (measurable_update z))).symm
  let d := fun y => V (v (insert c S) y)-V (v S y)
  let W := reveal μ R G
  have wR : Regular W := Lax641446Proofs.ScoreMarginals.regular_reveal μ R rg
  have rd : Regular d := (rv.comp (mv _)).sub (rv.comp (mv _))
  have bound : ∀ᵐ y ∂η, r * |d y|≤q*W (v S y) := by
    filter_upwards [supported] with y hy
    have e := endpoints D P sh i h mh (v S y) (x c) (y c) support hy
    change r * |V (put D i (v S y) (x c))-V (put D i (v S y) (y c))| ≤ q*∫ u, G (put D i (v S y) u) ∂Lax641446.PrimaryScoreLaw.amplitude at e
    rw [←assoc,←base,erase] at e
    exact e
  have ae := integral_mono_ae ((rd.integrable η).abs.const_mul r) (((wR.comp (mv S)).scale q).integrable η) bound
  rw [integral_const_mul,integral_const_mul] at ae
  have joint := (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs (f:=d) (μ:=η)) hr).trans ae
  have sub : reveal μ (insert c S) V x-reveal μ S V x=∫ y, d y ∂η :=
    (integral_sub ((rv.comp (mv _)).integrable η) ((rv.comp (mv _)).integrable η)).symm
  have inter : S∩R=S := Finset.inter_eq_left.mpr (fun t ht => Finset.mem_erase.mpr ⟨fun eq => fixed (eq ▸ ht),Finset.mem_univ _⟩)
  have tower := congrFun (Lax641446Proofs.ScoreMarginals.commute μ S R G rg.1 rg.2.choose rg.2.choose_spec) x
  change reveal μ S W x=_ at tower
  rw [inter] at tower
  rw [sub,←tower]
  exact joint

end
end Lax641446Proofs.FineAmplitude
