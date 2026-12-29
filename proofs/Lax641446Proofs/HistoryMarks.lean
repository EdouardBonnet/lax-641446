import Lax641446.HistoryMarks
import Lax641446Proofs.WeightedComparison
import Lax641446Proofs.HistoryVariation
import Lax641446Proofs.MarkedTrials

namespace Lax641446Proofs.HistoryMarks
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.ScoreKeys
open Lax641446.ScoreCells Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.PresentedTrials
open Lax641446.CumulativeComparison Lax641446.ComparisonTemplates Lax641446.FiniteWeights Lax641446.HistoryVariation
open Lax641446.PrimitiveFamily Lax641446.MarkedTrials Lax641446.ScorePathMenu Lax641446.WidthThreshold Lax641446.HistoryMarks
open scoped Classical NNReal
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters}

/--
---
conclusion: Lax641446.HistoryMarks.batch_marginal
---
Remove each earlier independent batch by the second projection and
the later history by the first projection. What remains is exactly
the product of the labelled trials at the chosen stage.
-/
theorem batch_marginal (P : Sampler M k) (l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage) :
    MeasurePreserving (pick (M:=M) (k:=k) l pre s post) (worldLaw P l (pre++s::post)) (batchLaw P (endSize k l pre) s) := by
  induction pre generalizing l with
  | nil =>
    have := Lax641446Proofs.ScoreHistory.probability P (nextSize k l s) post
    exact measurePreserving_fst
  | cons q qs ih =>
    have single := (Lax641446Proofs.PresentedTrials.distribution P (2^l) q.rate q.lower q.upper).1
    have batch : IsProbabilityMeasure (batchLaw P l q) := by unfold batchLaw; infer_instance
    have rest := Lax641446Proofs.ScoreHistory.probability P (nextSize k l q) (qs++s::post)
    exact (ih (nextSize k l q)).comp measurePreserving_snd

theorem same_cell {l : ℕ} (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage)
    (x : World M k l (pre++s::post)) (w v : Assignment b)
    (same : cell (levelNames old (pre++s::post) (pre.length+1) x) w=cell (levelNames old (pre++s::post) (pre.length+1) x) v) :
    let names := nextNames (previous old pre s post x) (pick l pre s post x)
    cell names w=cell names v := by
  induction pre generalizing l with
  | nil => cases post <;> exact same
  | cons q qs ih => exact ih (nextNames old x.1) x.2 same

private theorem match_rows {l n r N : ℕ} (α : ℝ) (cnt : n+r=N) (old : Names b l) (x : Fin N → Lax641446.PresentedTrials.Sample M k (2^l))
    (w v : Assignment b) (same : cell (refine old (fun i => questions (x i))) w=cell (refine old (fun i => questions (x i))) v) :
    (fun i => x (i.cast cnt))∈marked M k (2^l) n r α w ↔ (fun i => x (i.cast cnt))∈marked M k (2^l) n r α v := by
  subst N
  change x∈marked M k (2^l) n r α w ↔ x∈marked M k (2^l) n r α v
  rw [←Lax641446Proofs.MarkedTrials.cell_event M k n r α old x w,←Lax641446Proofs.MarkedTrials.cell_event M k n r α old x v,same]

private theorem pulled {n r : ℕ} (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post) (cnt : n+r=s.count)
    (x : WorldPair M k js) (w v : Assignment b)
    (same : cell (levelNames Fin.elim0 js (pre.length+1) x.1.2) w=cell (levelNames Fin.elim0 js (pre.length+1) x.1.2) v) :
    (fun i => coordinate pre s post eq x (i.cast cnt))∈marked M k (2^(endSize k 0 pre)) n r s.rate w ↔
    (fun i => coordinate pre s post eq x (i.cast cnt))∈marked M k (2^(endSize k 0 pre)) n r s.rate v := by
  subst js
  exact match_rows s.rate cnt (previous Fin.elim0 pre s post x.1.2) (pick 0 pre s post x.1.2) w v (same_cell Fin.elim0 pre s post x.1.2 w v same)

private theorem core_law (P : Sampler M k) (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    (r : ℕ → ℝ) (pos : ∀ i, 0<r i) :
    MeasurePreserving (coordinate (M:=M) (k:=k) pre s post eq)
      ((Lax641446.FrozenScoreExperiment.law P 0 js).prod (Lax641446.HistoryNoise.noiseLaw k 0 js r)) (batchLaw P (endSize k 0 pre) s) := by
  subst js
  have := (Lax641446Proofs.HistoryNoise.support (M:=M) k 0 (pre++s::post) r pos).1
  have := Lax641446Proofs.ScoreHistory.probability P 0 (pre++s::post)
  have := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 (pre++s::post)).1
  exact ((batch_marginal P 0 pre s post).comp measurePreserving_snd).comp measurePreserving_fst

private theorem renumber {N n : ℕ} (e : n=N) {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : Fin N → Y => fun i : Fin n => x (i.cast e)) (Measure.pi (fun _ : Fin N => μ)) (Measure.pi (fun _ : Fin n => μ)) := by
  subst N
  exact MeasurePreserving.id _

theorem released (H : Plan U k) (P : Sampler M k) (pre : List Stage) (s : Stage) (post : List Stage) (eq : H.history=pre++s::post)
    (n r : ℕ) (cnt : n+r=s.count) :
    (∀ i, MeasurableSet (active (M:=M) H pre s post eq n r cnt i)) ∧
    ∀ w, (law H P).real {z | z∈active H pre s post eq n r cnt (label H pre.length z w)} =
      (Measure.pi (fun _ : Fin (n+r) => sampleLaw P (2^(endSize k 0 pre)) s.rate s.lower s.upper)).real (marked M k (2^(endSize k 0 pre)) n r s.rate w) := by
  let J := 2^(endSize k 0 pre)
  let ρ := sampleLaw P J s.rate s.lower s.upper
  let d := fun z : WorldPair M k H.history => fun i : Fin (n+r) => coordinate pre s post eq z (i.cast cnt)
  have := (Lax641446Proofs.PresentedTrials.distribution P J s.rate s.lower s.upper).1
  have base := core_law P H.history pre s post eq H.radius (fun i => ((Lax641446Proofs.FundedHistory.stages H).2.2.2 i).1)
  have rnd : MeasurePreserving d (law H P) (Measure.pi (fun _ : Fin (n+r) => ρ)) := (renumber cnt ρ).comp base
  have evt w := Lax641446Proofs.MarkedTrials.marked_m M k J n r s.rate w
  constructor
  · intro i
    change MeasurableSet {z | ∃ w, label H pre.length z w=i ∧ d z ∈marked M k J n r s.rate w}
    simp only [Set.ofPred_exists,Set.ofPred_and]
    exact MeasurableSet.iUnion fun w => (measurableSet_eq_fun (Lax641446Proofs.HistoryVariation.cell_m H pre.length w) measurable_const).inter (rnd.measurable (evt w))
  · intro w
    have same : {z | z∈active H pre s post eq n r cnt (label H pre.length z w)}=d ⁻¹' marked M k J n r s.rate w := by
      ext z
      constructor
      · rintro ⟨v,hl,marked⟩
        exact (pulled H.history pre s post eq cnt z v w ((index H pre.length).injective hl)).1 marked
      · intro mem; exact ⟨w,rfl,mem⟩
    rw [same,Measure.real,Measure.real,←rnd.map_eq,Measure.map_apply rnd.measurable (evt w)]

theorem compare_raw (H : Plan U k) (P : Sampler M k) (D : BitSystem b) (same : M.system=system D)
    (before : List StageChoice) (S : StageChoice) (later : List StageChoice) (split : H.choices.reverse=before++S::later)
    (hm : U.modes=modes M) (hp : U.p=M.p) (hu : U.least≤1) (floor : ∀ v, 0<target M v → U.least≤target M v)
    (a R : ℕ) (fit : endSize k 0 H.history+endSize k 0 H.history≤a)
    (room : (⌈radius H before.length⌉₊:ℝ)+H.radius (before.length+1)≤R) :
    let J := 2^(endSize k 0 (before.map live))
    let c := U.T/U.marked J S
    ∃ (eq : H.history=before.map live++live S::later.map live) (cnt : S.batch+(S.slots/2-S.batch)=(live S).count)
      (V : Scheme b a), Lax641446.HistoryPrices.Accounts V (fun g => c *
        Lax641446.HistoryPrices.variationCost H (before.map live).length
          (active H (before.map live) (live S) (later.map live) eq _ _ cnt) (law H P) g) ∧
      V.bounded R ∧ V.raw (fun _ _ => 1)≤c*Lax641446.HistoryVariation.cells H before.length*(15/(8*H.radius (before.length+1))) ∧
      (∀ w, Perfect D w → V.raw (fun X Y => |X w-Y w|)≤U.budget) ∧
      ∀ h : Score b → Bool, Measurable h →
        c*variation H P (before.map live).length (active H (before.map live) (live S) (later.map live) eq _ _ cnt) h ≤
            V.raw (fun X Y => disagree (h X) (h Y)) := by
  let pre := before.map live
  let l := endSize k 0 pre
  let J := 2^l
  let s := live S
  let r := S.slots/2-S.batch
  have paid := Lax641446Proofs.FundedHistory.at_stage H before S later split
  have cnt : S.batch+r=s.count := by have h := paid.fits; change S.batch+(S.slots/2-S.batch)=S.slots/2; omega
  have eq : H.history=pre++s::later.map live := by simp [Plan.history,split,pre,s]
  let act := active (M:=M) H pre s (later.map live) eq S.batch r cnt
  have rel := released H P pre s (later.map live) eq S.batch r cnt
  have rate : s.rate=(S.replacement:ℝ) := by
    have hp : 0≤(S.replacement:ℝ) := by exact_mod_cast paid.rate_pos.le
    simp [s,live,min_eq_right (paid.rate_half.trans (by norm_num : (1:ℝ)/2≤1)),max_eq_right hp]
  have raw := Lax641446Proofs.HistoryVariation.stage_raw H P pre.length act rel.1 a R fit (by simpa [pre] using room)
  obtain ⟨V,rep,bounded,mass,witness,grad⟩ := raw
  have markedPos : 0 < U.marked J S := lt_min U.p_pos (mul_pos (by exact_mod_cast U.delta_pos) (by
    unfold Parameters.matchRate Parameters.families
    have h : 0<(S.replacement:ℝ) := by exact_mod_cast paid.rate_pos
    have m : 0<(U.modes:ℝ) := by exact_mod_cast U.modes_pos
    positivity))
  let W : ℝ≥0 := ⟨U.T/U.marked J S,(div_pos U.T_pos markedPos).le⟩
  let Y := Lax641446.WeightedComparison.scale V W
  refine ⟨eq,cnt,Y,?_,Lax641446Proofs.WeightedComparison.bounded V W R bounded,?_,?_,?_⟩
  · intro g mg
    rw [Lax641446Proofs.WeightedComparison.raw,rep g mg]
    rfl
  · rw [Lax641446Proofs.WeightedComparison.raw]
    change (W:ℝ)*V.raw (fun _ _ => 1) ≤ (W:ℝ)*Lax641446.HistoryVariation.cells H before.length*(15/(8*H.radius (before.length+1)))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ W.coe_nonneg
    simpa only [pre,List.length_map] using mass
  · intro w good
    rw [Lax641446Proofs.WeightedComparison.raw,witness,rel.2 w]
    let old : Names b l := fun _ => none
    have pay := Lax641446Proofs.MarkedTrials.funded P D same w good old U S paid hm hp hu floor
    have ev : {x | cell (refine old (fun i => questions (x i))) w ∈ marks M k S.batch r S.replacement old x} =
        marked M k J S.batch r S.replacement w := by ext x; exact Lax641446Proofs.MarkedTrials.cell_event _ _ _ _ _ _ _ _
    dsimp only at pay
    rw [ev] at pay
    have changeRate (u v : ℝ) (lo : 0≤u) (hi : u≤1) (lv : 0≤v) (hv : v≤1) (eq : u=v) :
        (Measure.pi (fun _ : Fin (S.batch+r) => sampleLaw P J u lo hi)).real (marked M k J S.batch r u w) =
        (Measure.pi (fun _ : Fin (S.batch+r) => sampleLaw P J v lv hv)).real (marked M k J S.batch r v w) := by subst v; rfl
    rw [changeRate s.rate S.replacement s.lower s.upper (by exact_mod_cast paid.rate_pos.le)
      (paid.rate_half.trans (by norm_num)) rate]
    exact pay
  · intro h mh
    rw [Lax641446Proofs.WeightedComparison.raw]
    exact mul_le_mul_of_nonneg_left (grad h mh) W.coe_nonneg

/--
---
conclusion: Lax641446.HistoryMarks.compare
---
Extract the full labelled batch with its product law. The actual
refined cell determines every empirical hit, so marking its witness
has the probability bounded by the funded batch estimate. Scaling
the numerical gradient comparison gives the same weight for every
lookup and the prescribed budget at every perfect assignment.
-/
theorem compare (H : Plan U k) (P : Sampler M k) (D : BitSystem b) (same : M.system=system D)
    (before : List StageChoice) (S : StageChoice) (later : List StageChoice) (split : H.choices.reverse=before++S::later)
    (hm : U.modes=modes M) (hp : U.p=M.p) (hu : U.least≤1) (floor : ∀ v, 0<target M v → U.least≤target M v)
    (a R : ℕ) (fit : endSize k 0 H.history+endSize k 0 H.history≤a)
    (room : (⌈radius H before.length⌉₊:ℝ)+H.radius (before.length+1)≤R) :
    let J := 2^(endSize k 0 (before.map live))
    let c := U.T/U.marked J S
    ∃ (eq : H.history=before.map live++live S::later.map live) (cnt : S.batch+(S.slots/2-S.batch)=(live S).count)
      (V : Scheme b a), V.bounded R ∧ V.raw (fun _ _ => 1)≤c*Lax641446.HistoryVariation.cells H before.length*(15/(8*H.radius (before.length+1))) ∧
      (∀ w, Perfect D w → V.raw (fun X Y => |X w-Y w|)≤U.budget) ∧
      ∀ h : Score b → Bool, Measurable h →
        c*variation H P (before.map live).length (active H (before.map live) (live S) (later.map live) eq _ _ cnt) h ≤
            V.raw (fun X Y => disagree (h X) (h Y)) := by
  obtain ⟨eq,cnt,V,_,rest⟩ := compare_raw H P D same before S later split hm hp hu floor a R fit room
  exact ⟨eq,cnt,V,rest⟩

end
end Lax641446Proofs.HistoryMarks
