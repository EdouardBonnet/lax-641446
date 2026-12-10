import Lax641446.CumulativeComparison
import Lax641446Proofs.NamedComparison
import Lax641446Proofs.FundedHistory

namespace Lax641446Proofs.CumulativeComparison
open MeasureTheory Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.ExteriorSelection
open Lax641446.ScoreHistory Lax641446.ScoreKeys Lax641446.RoundedScores Lax641446.PresentedTrials
open Lax641446.ComparisonTemplates Lax641446.FiniteWeights Lax641446.CumulativeComparison
open scoped Classical NNReal
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters}
local instance namesSpace (b a : ℕ) : MeasurableSpace (Names b a) := ⊤
local instance namesDiscrete (b a : ℕ) : DiscreteMeasurableSpace (Names b a) := ⟨fun _ => trivial⟩

private theorem end_m {l : ℕ} (old : Names b l) (js : List Stage) :
    Measurable (ending (M:=M) (k:=k) old js) := by
  induction js generalizing l with
  | nil => exact measurable_const
  | cons j js ih =>
    let f (o : Names b (nextSize k l j)) := ending (M:=M) (k:=k) o js
    have mf : Measurable (Function.uncurry f) := measurable_from_prod_countable_right (fun o => ih o)
    exact mf.comp (((Lax641446Proofs.ScoreHistory.names_m old j).comp measurable_fst).prodMk measurable_snd)

private def join {d a : ℕ} (_fit : d+d≤a) (x y : Names b d) : Names b a :=
  fun i => if h : i.val<d+d then Fin.addCases x y ⟨i.val,h⟩ else none

private theorem split_rows {d a : ℕ} (fit : d+d≤a) (x y : Names b d) {w v : Assignment b}
    (same : restrictBits (join fit x y) w = restrictBits (join fit x y) v) :
    restrictBits x w=restrictBits x v ∧ restrictBits y w=restrictBits y v := by
  have atIndex (t : Fin (d+d)) : join fit x y (t.castLE fit) = Fin.addCases x y t := by
    unfold join
    change (if ht : t.val<d+d then Fin.addCases x y ⟨t.val,ht⟩ else none)=Fin.addCases x y t
    rw [dif_pos t.isLt]
  constructor
  · funext i
    have z := congrFun same ((Fin.castAdd d i).castLE fit)
    simpa only [restrictBits,atIndex,Fin.addCases_left] using z
  · funext i
    have z := congrFun same ((Fin.natAdd d i).castLE fit)
    simpa only [restrictBits,atIndex,Fin.addCases_right] using z

private def names {a : ℕ} (H : Plan U k) (fit : endSize k 0 H.history+endSize k 0 H.history≤a)
    (z : WorldPair M k H.history) : Lax641446.NamedComparison.Lists b a :=
  fun _ => join fit (ending Fin.elim0 H.history z.1.1) (ending Fin.elim0 H.history z.1.2)

private theorem named {a : ℕ} (H : Plan U k) (fit : endSize k 0 H.history+endSize k 0 H.history≤a)
    : Measurable (names (M:=M) H fit) := by
  let n := endSize k 0 H.history
  let combine (p : Names b n × Names b n) : Lax641446.NamedComparison.Lists b a := fun _ => join fit p.1 p.2
  have m := end_m (M:=M) (k:=k) (Fin.elim0 : Names b 0) H.history
  exact (measurable_of_finite combine).comp ((m.comp (measurable_fst.comp measurable_fst)).prodMk
    (m.comp (measurable_snd.comp measurable_fst)))

private def pair (js : List Stage) (j : ℕ) : Bool → WorldPair M k js → Score b
  | false => first js
  | true => second js j

private theorem measurable_pair (H : Plan U k) (P : Sampler M k) (j : ℕ) (side : Bool) :
    Measurable (pair (M:=M) (k:=k) H.history j side) := by
  let js := H.history
  let old : Names b 0 := Fin.elim0
  have m0 := (Lax641446Proofs.FrozenScoreExperiment.demand P old js).measurable
  cases side with
  | false => exact m0.comp measurable_fst
  | true =>
    have active := (Lax641446Proofs.FundedHistory.stages H).2.2.1
    have ms := (Lax641446Proofs.ScoreHistory.demand_marginal P 0 js).measurable
    apply measurable_pi_lambda
    intro w
    have m := (measurable_pi_apply w).comp ms
    have md := (Lax641446Proofs.ScoreHistory.cumulative P U.p U.stages U.p_pos U.stages_pos old js
      (fun s hs => (active s hs).1) (j+1) w).1
    have updated : Measurable (fun x : World M k 0 js => after old js (j+1) x w) := by
      simpa only [Pi.add_def,Function.comp_apply,sub_add_cancel] using md.add m
    have mn : Measurable (fun z : WorldPair M k js => Lax641446.HistoryNoise.shift old js j z.1.2 z.2 w) := (Lax641446Proofs.HistoryNoise.measurable (M:=M) (k:=k) old js j w).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact ((m.comp (measurable_fst.comp measurable_fst)).add (updated.comp (measurable_snd.comp measurable_fst))).add mn

private theorem local_rows {a : ℕ} (H : Plan U k) (fit : endSize k 0 H.history+endSize k 0 H.history≤a)
    (j : ℕ) (z : WorldPair M k H.history) (side) (w v : Assignment b)
    (same : restrictBits (names H fit z side) w=restrictBits (names H fit z side) v) :
    pair H.history j side z w=pair H.history j side z v := by
  let js := H.history
  let old : Names b 0 := Fin.elim0
  obtain ⟨hl,hr⟩ := split_rows fit (ending old js z.1.1) (ending old js z.1.2) same
  have left : Lax641446.ScoreCells.cell (ending old js z.1.1) w=Lax641446.ScoreCells.cell (ending old js z.1.1) v :=
    congrArg (Lax641446.ScoreCells.number _) hl
  have right : Lax641446.ScoreCells.cell (ending old js z.1.2) w=Lax641446.ScoreCells.cell (ending old js z.1.2) v :=
    congrArg (Lax641446.ScoreCells.number _) hr
  have init (ss : List Stage) (t : World M k 0 ss) : after old ss 0 t=start 0 ss t := by cases ss <;> rfl
  have initial := init js z.1.1
  have frozen (u) := (Lax641446Proofs.ScoreHistory.locality old js 0 z.1.1 u).1
  have curr (t u) := (Lax641446Proofs.ScoreHistory.locality old js t z.1.2 u).1
  have no (u) := Lax641446Proofs.HistoryNoise.localization old js j z.1.2 z.2 u
  have f : start 0 js z.1.1 w=start 0 js z.1.1 v := by rw [←initial,frozen,frozen,left]
  have c (t) : after old js t z.1.2 w=after old js t z.1.2 v := by rw [curr,curr,right]
  have n : Lax641446.HistoryNoise.shift old js j z.1.2 z.2 w=Lax641446.HistoryNoise.shift old js j z.1.2 z.2 v := by rw [no,no,right]
  cases side
  · exact congrArg₂ (·+·) f (c 0)
  · exact congrArg₂ (·+·) (congrArg₂ (·+·) f (c (j+1))) n

private theorem supported (H : Plan U k) (P : Sampler M k) (j : ℕ) (R : ℕ) (room : radius H j≤R) :
    IsProbabilityMeasure (law H P) ∧ ∀ᵐ z ∂law H P, ∀ side w, |pair H.history j side z w|≤R := by
  let μ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let η := Lax641446.HistoryNoise.noiseLaw k 0 H.history H.radius
  have positive := fun i => ((Lax641446Proofs.FundedHistory.stages H).2.2.2 i).1
  have history := Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history
  have radii := Lax641446Proofs.HistoryNoise.support (M:=M) k 0 H.history H.radius positive
  have p : IsProbabilityMeasure μ := history.1
  have n : IsProbabilityMeasure η := radii.1
  refine ⟨inferInstanceAs (IsProbabilityMeasure (μ.prod η)),?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=η)).ae history.2,
    (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=η)).ae radii.2] with z hz hn side w
  have noise := (hn Fin.elim0 z.1.2 w j).1
  cases side
  · exact (hz Fin.elim0 0 w).trans ((le_add_of_nonneg_right ((abs_nonneg _).trans noise)).trans room)
  · exact ((abs_add_le ..).trans (add_le_add (hz Fin.elim0 (j+1) w) noise)).trans room

/--
---
conclusion: Lax641446.CumulativeComparison.realized
---
Use the full frozen and active terminal lists at both endpoints. The
recursive locality identities make the scores constant on each answer
row. Partitioning their joint law by the padded lists yields a finite
numerical scheme. Its absolute difference has the funded truth cost.
-/
theorem realized (H : Plan U k) (P : Sampler M k) (j : ℕ) (valid : j<U.stages) (a R : ℕ)
    (fit : endSize k 0 H.history+endSize k 0 H.history≤a) (room : radius H j≤R) :
    ∃ S : Scheme b a, Represents H P j S ∧ S.bounded R ∧ S.raw (fun _ _ => 1)=weight U ∧
      (∀ w, S.raw (fun X Y => |Y w-X w|)≤U.budget/2) ∧
      S.seeds=(b+1)^(2*a) ∧ S.dimension=2*2^a := by
  obtain ⟨p,sup⟩ := supported H P j R room
  let X : Lax641446.NamedComparison.Sample b a (WorldPair M k H.history) :=
    ⟨law H P,inferInstance,names H fit,pair H.history j,named H fit,measurable_pair H P j,local_rows H fit j⟩
  let W : ℝ≥0 := ⟨weight U,div_nonneg (mul_nonneg U.T_pos.le (Nat.cast_nonneg _)) U.e_pos.le⟩
  let S := Lax641446.NamedComparison.scheme X W
  obtain ⟨bound,mass,seeds,dim⟩ := Lax641446Proofs.NamedComparison.support X W R sup
  have rep : Represents H P j S := fun g mg hi => Lax641446Proofs.NamedComparison.raw X W g mg hi
  refine ⟨S,rep,bound,mass.trans ?_,?_,seeds,dim⟩
  · change weight U * (law H P).real Set.univ=weight U
    simp
  · intro w
    obtain ⟨_,_,fits,radii⟩ := Lax641446Proofs.FundedHistory.stages H
    have h := (Lax641446Proofs.HistoryNoise.cumulative P U.p U.stages U.p_pos U.stages_pos Fin.elim0 H.history
      (fun s hs => (fits s hs).1) H.radius (fun i => (radii i).1) (j+1) j w).1.abs
    rw [rep (fun X Y => |Y w-X w|) (continuous_abs.measurable.comp (((measurable_pi_apply w).comp measurable_snd).sub
      ((measurable_pi_apply w).comp measurable_fst))) h]
    exact Lax641446Proofs.FundedHistory.cumulative H P Fin.elim0 w j valid

private theorem zero_one (c : Bool) : 0 ≤ indicator c ∧ indicator c≤1 := by cases c <;> norm_num [indicator]
private theorem disagreement (c d : Bool) : 0≤disagree c d ∧ disagree c d≤1 := by cases c <;> cases d <;> norm_num [disagree]

private theorem bounded_one {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (mf : Measurable f) (bound : ∀ x, 0≤f x ∧ f x≤1) : Integrable f μ := by
  apply Integrable.of_bound mf.aestronglyMeasurable 1
  filter_upwards with x
  exact (Real.norm_of_nonneg (bound x).1).le.trans (bound x).2

private theorem average_error {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (η : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] (before : X → Bool) (after : X × Y → Bool)
    (mb : Measurable before) (ma : Measurable after) :
    (∫ x, (indicator (before x) - ∫ y, indicator (after (x,y)) ∂η)^2 ∂μ) ≤
      ∫ z, disagree (before z.1) (after z) ∂μ.prod η := by
  let f := fun z => indicator (after z)
  let d := fun z : X × Y => disagree (before z.1) (after z)
  let m := fun x => ∫ y, f (x,y) ∂η
  have mf : Measurable f := (measurable_of_finite indicator).comp ma
  have md : Measurable d := (measurable_of_finite (Function.uncurry disagree)).comp ((mb.comp measurable_fst).prodMk ma)
  have mi : Measurable m := mf.stronglyMeasurable.integral_prod_right'.measurable
  have di := bounded_one (μ.prod η) md (fun z => disagreement _ _)
  have fiber (x : X) : Integrable (fun y => f (x,y)) η := bounded_one _ (mf.comp (measurable_const.prodMk measurable_id)) (fun _ => zero_one _)
  have cap (x : X) : 0≤m x ∧ m x≤1 := by
    refine ⟨integral_nonneg (fun y => (zero_one _).1),?_⟩
    simpa only [integral_const,probReal_univ,one_smul] using integral_mono (fiber x) (integrable_const 1) (fun y => (zero_one _).2)
  have sq (x) : 0≤(indicator (before x)-m x)^2 ∧ (indicator (before x)-m x)^2≤1 := by
    obtain ⟨l,r⟩ := cap x
    refine ⟨sq_nonneg _,?_⟩
    cases c : before x <;> simp only [indicator,Bool.false_eq_true,if_false,if_true,zero_sub,neg_sq] <;> nlinarith [mul_nonneg l (sub_nonneg.mpr r)]
  rw [integral_prod _ di]
  apply integral_mono (bounded_one _ (((measurable_of_finite indicator).comp mb).sub mi |>.pow_const 2) sq) di.integral_prod_left
  intro x
  have ff (d : Bool) : disagree false d=indicator d := by cases d <;> rfl
  have tt (d : Bool) : disagree true d=1-indicator d := by cases d <;> norm_num [disagree,indicator]
  obtain ⟨l,r⟩ := cap x
  change (indicator (before x)-m x)^2 ≤ ∫ y, disagree (before x) (after (x,y)) ∂η
  cases c : before x with
  | false =>
    simp only [ff]
    change (0-m x)^2≤m x
    nlinarith [mul_nonneg l (sub_nonneg.mpr r)]
  | true =>
    simp only [tt]
    change (1-m x)^2≤∫ y, (fun _ : Y => (1:ℝ)) y - f (x,y) ∂η
    rw [integral_sub (integrable_const 1) (fiber x),integral_const,probReal_univ,one_smul]
    change (1-m x)^2≤1-m x
    nlinarith [mul_nonneg l (sub_nonneg.mpr r)]

/--
---
conclusion: Lax641446.CumulativeComparison.transfer
---
For a fixed sampled history, the initial lookup is Boolean. Its
distance from the noise-averaged updated lookup equals the conditional
disagreement probability. Squaring only decreases this probability.
Integrate and divide by the funded positive comparison weight.
-/
theorem transfer (H : Plan U k) (P : Sampler M k) (j : ℕ) {a : ℕ} (S : Scheme b a) (rep : Represents H P j S)
    (h : Score b → Bool) (mh : Measurable h) (ν : ℝ) (low : S.raw (fun X Y => disagree (h X) (h Y)) ≤ U.T*ν) :
    (∫ x, (indicator (h (Lax641446.FrozenScoreExperiment.score Fin.elim0 H.history 0 x))-smoothed H j h x)^2
      ∂Lax641446.FrozenScoreExperiment.law P 0 H.history) ≤ U.e*ν/U.stages := by
  let μ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let η := Lax641446.HistoryNoise.noiseLaw k 0 H.history H.radius
  have p : IsProbabilityMeasure μ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  have n : IsProbabilityMeasure η := (Lax641446Proofs.HistoryNoise.support (M:=M) k 0 H.history H.radius
    (fun i => ((Lax641446Proofs.FundedHistory.stages H).2.2.2 i).1)).1
  let before := h ∘ Lax641446.FrozenScoreExperiment.score Fin.elim0 H.history 0 (M:=M) (k:=k)
  let after := h ∘ second (M:=M) (k:=k) H.history j
  have mb : Measurable before := mh.comp (Lax641446Proofs.FrozenScoreExperiment.demand P Fin.elim0 H.history).measurable
  have ma : Measurable after := mh.comp (measurable_pair H P j true)
  let D := fun z => disagree (before z.1) (after z)
  have dis : Measurable (Function.uncurry disagree) := measurable_of_finite _
  have di : Integrable D (μ.prod η) := bounded_one _ (dis.comp ((mb.comp measurable_fst).prodMk ma)) (fun z => disagreement _ _)
  have cost := rep (fun X Y => disagree (h X) (h Y)) (dis.comp ((mh.comp measurable_fst).prodMk (mh.comp measurable_snd))) di
  rw [cost] at low
  let I := ∫ z, D z ∂μ.prod η
  change U.T*U.stages/U.e*I ≤ U.T*ν at low
  apply (average_error μ η before after mb ma).trans
  change I ≤ U.e*ν/U.stages
  rw [le_div_iff₀ (by exact_mod_cast U.stages_pos)]
  apply (mul_le_mul_iff_right₀ U.T_pos).mp
  obtain h' := (div_le_iff₀ U.e_pos).mp (show U.T*U.stages*I/U.e≤U.T*ν by simpa only [div_mul_eq_mul_div] using low)
  linarith only [h']

end
end Lax641446Proofs.CumulativeComparison
