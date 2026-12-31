import Lax641446.MatchedPrices
import Lax641446Proofs.SplitPrices

namespace Lax641446Proofs.MatchedPrices
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.ExteriorSelection Lax641446.PresentedTrials Lax641446.RoundedScores
open Lax641446.CumulativeComparison Lax641446.HistoryProjection Lax641446.HistoryVariation
open Lax641446.ScoreIntegrals Lax641446.AdjacentNoise Lax641446.CellSmoothing
open Lax641446.ForcedHistory Lax641446.StageComparisons Lax641446.FiniteLaws
open Lax641446.FormulaComparisons Lax641446.ComparisonTemplates
open scoped Classical
noncomputable section
open Lax641446.HistoryPrices Lax641446.ConditionalWorld Lax641446.ConditionalHistory
open Lax641446.ProgramBank Lax641446.GapReduction Lax641446.UniformMixtures
open Lax641446.ScorePathMenu
open Lax641446.WorldCoupling Lax641446.LinkedMarks Lax641446.TrialCoupling
open Lax641446.CommonDraws Lax641446.SplitPrices Lax641446.ScoreKeys
open Lax641446.CommonMenu Lax641446.FormulaSchedule Lax641446.ProgramPatterns
open Lax641446.MatchedPrices
set_option backward.isDefEq.respectTransparency false

theorem compare {b d : ℕ} {X : Type} [MeasurableSpace X] {Y : Type} [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {R : X → Y → Prop} (h : Coupled μ ν R) (f : Bool → X → Score b) (f' : Bool → Y → Score d)
    (mf : ∀ s, Measurable (f s)) (mf' : ∀ s, Measurable (f' s))
    {S : Cube b → Cube d → Prop} (same : ∀ x y, R x y → ∀ s, Related S (f s x) (f' s y))
    {g : Score b → Score b → ℝ} {g' : Score d → Score d → ℝ}
    (hg : Test g) (hg' : Test g') (eq : Agrees S g g') :
    value μ f g=value ν f' g' :=
  Lax641446.CommonDraws.expectation h _ _ (hg.1.comp ((mf false).prodMk (mf true)))
    (hg'.1.comp ((mf' false).prodMk (mf' true)))
    (fun x y t => eq _ _ _ _ (same x y t false) (same x y t true))

variable {b d k : ℕ} {U : Parameters} {M : Tests b} {N : Tests d} (H : Plan U k)
    {r : Relabel M N} {R : Cube b → Cube d → Prop}
variable (P : Sampler M k) (Q : Sampler N k)
    {L : Laws H M} {K : Laws H N} (h : Paired H r R L K)
    {g : Score b → Score b → ℝ} {g' : Score d → Score d → ℝ}
    (mg : Test g) (mg' : Test g') (eq : Agrees R g g')

include P Q h mg mg' eq

theorem prior (j : ℕ) :
    cumulative H j L.ordinary g=cumulative H j K.ordinary g' := by
  unfold Lax641446.HistoryPrices.cumulative
  congr 1
  refine Lax641446.CommonDraws.expectation h.common _ _ ?_ ?_ ?_
  · exact mg.1.comp ((CumulativeComparison.measurable_pair H P j false).prodMk
      (CumulativeComparison.measurable_pair H P j true))
  · exact mg'.1.comp ((CumulativeComparison.measurable_pair H Q j false).prodMk
      (CumulativeComparison.measurable_pair H Q j true))
  · intro x y xy
    have pair := Lax641446.LinkedScores.scores _ x y xy j j
    exact eq _ _ _ _ pair.1 pair.2.1

theorem marked (j : ℕ) (A : Fin (cells H j-1+1) → Set (Space H M))
    (B : Fin (cells H j-1+1) → Set (Space H N)) (ma : ∀ i, MeasurableSet (A i))
    (mb : ∀ i, MeasurableSet (B i))
    (same : ∀ i x y, Noisy r R k H.history x y → (x∈A i ↔ y∈B i)) :
    variationCost H j A L.ordinary g=variationCost H j B K.ordinary g' := by
  unfold variationCost
  apply Finset.sum_congr rfl
  intro i _
  have matched := Lax641446.ScoreIntegrals.restrict h.common _ _ (ma i) (mb i) (same i)
  refine compare (Lax641446.CommonDraws.pair matched (CommonDraws.identical _)) _ _
    (Lax641446.HistoryPrices.cell_measurable H P _ _) (Lax641446.HistoryPrices.cell_measurable H Q _ _) ?_ mg mg' eq
  intro x y xy side w v hv
  have hs := (Lax641446.LinkedScores.scores _ _ _ xy.1 j j).2.1 w v hv
  have hl := Lax641446.LinkedScores.labels H j _ _ xy.1 w v hv
  simp only [cellEnd,adjust,xy.2,hs,hl]

theorem projected (pre : List Stage) (s : Stage) (post : List Stage) (e : H.history=pre++s::post)
    (erased : Option (Finset (Fin s.count))) :
    projection H pre s post e erased L.ordinary g=projection H pre s post e erased K.ordinary g' := by
  unfold projection
  apply Finset.sum_congr rfl
  intro i _
  refine compare (Lax641446.CommonDraws.pair h.common (CommonDraws.identical _)) _ _
    (Lax641446.HistoryPrices.projection_measurable H P _ _ _ _ _ _)
    (Lax641446.HistoryPrices.projection_measurable H Q _ _ _ _ _ _) ?_ mg mg' eq
  intro x y xy side w v hv
  obtain ⟨hc,hs⟩ := Lax641446.LinkedScores.projection _ pre s post e erased _ _ xy.1 w v hv
  have hb := (Lax641446.LinkedScores.scores _ _ _ xy.1 pre.length (pre.length+1)).2.2.2 w v hv
  cases side <;> simp only [projectEnd,xy.2,hs,hc,hb,Bool.false_eq_true,↓reduceIte]

theorem changed (pre : List Stage) (s : Stage) (post : List Stage) (e : H.history=pre++s::post)
    {n : ℕ} (pos : 0<n) (slot : Fin n → Fin s.count) (req : Request M) :
    adjacent H pre.length (L.changed pre s post e pos slot req) g =
    adjacent H pre.length (K.changed pre s post e pos slot (request r req)) g' := by
  have positive := fun i => ((Lax641446.FundedHistory.stages H).2.2.2 i).1
  have := (Lax641446.HistoryNoise.support (M:=M) k 0 H.history H.radius positive).1
  have c := h.forced pre s post e pos slot req
  refine compare (Lax641446.CommonDraws.pair c (CommonDraws.identical _)) _ _
    (fun _ => AdjacentNoise.score_m H P _ _) (fun _ => AdjacentNoise.score_m H Q _ _) ?_ mg mg' eq
  intro x y xy side
  exact (Lax641446.LinkedScores.scores _ _ _ xy pre.length (if side then pre.length+1 else pre.length)).2.2.1

def reindex (r : Relabel M N) : Form M ≃ Form N :=
  Equiv.optionCongr (Equiv.sumCongr (Equiv.refl _) (request r))

theorem stage_cost (a : Rates r) (both : (∀ w, ∃ v, R w v) ∧ (∀ v, ∃ w, R w v))
    (before : List StageChoice) (S : StageChoice) (later : List StageChoice) (u : Form M) :
    Lax641446.HistoryPrices.stage H L before S later u g=
      Lax641446.HistoryPrices.stage H K before S later (reindex r u) g' := by
  unfold Lax641446.HistoryPrices.stage
  dsimp only
  split
  next e =>
    rcases u with _|(i|req)
    · simp only [show reindex r none=none from rfl]
      split
      next cnt =>
        exact congrArg (fun x => _ * x) (marked H P Q h mg mg' eq _ _ _
          (HistoryMarks.released H P _ _ _ e _ _ cnt).1
          (HistoryMarks.released H Q _ _ _ e _ _ cnt).1
          (Lax641446.LinkedMarks.active_iff a both H _ _ _ _ _ _ cnt))
      · rfl
    · simp only [show reindex r (some (.inl i))=some (.inl i) from rfl]
      split
      · exact congrArg (fun x => _ * x) (projected H P Q h mg mg' eq _ _ _ e _)
      · rfl
    · cases req with
      | none =>
        simp only [show reindex r (some (.inr none))=some (.inr none) from rfl,
          Lax641446.ForcedBudget.count,Lax641446.ForcedBudget.allowance]
        split
        next v => exact congrArg (fun x => _ * x) (changed H P Q h mg mg' eq _ _ _ e v.1 (fun i => i.castLE v.2) none)
        · rfl
      | some u =>
        simp only [show reindex r (some (.inr (some u)))=some (.inr (some (modesMap r u.1,u.2))) from rfl,
          Lax641446.ForcedBudget.count,Lax641446.ForcedBudget.allowance]
        split
        next v => exact congrArg (fun x => _ * x) (changed H P Q h mg mg' eq _ _ _ e v.1 (fun i => i.castLE v.2) (some u))
        · rfl
  · rfl

omit P Q h mg mg' eq

/--
---
conclusion: Lax641446.MatchedPrices.transfer
---
The coupled histories give equal integrals in each cumulative and
variation term. Pair the projected comparisons by their deletion
flag and the forced comparisons by the induced request bijection.
Reindex the sum of all stage contributions.
-/
theorem transfer (P : Sampler M k) (Q : Sampler N k) (a : Rates r)
    (both : (∀ w, ∃ v, R w v) ∧ (∀ v, ∃ w, R w v))
    {L : Laws H M} {K : Laws H N} (h : Paired H r R L K)
    {g : Score b → Score b → ℝ} {g' : Score d → Score d → ℝ}
    (mg : Test g) (mg' : Test g') (eq : Agrees R g g') :
    total H L g=total H K g' := by
  unfold total
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => prior H P Q h mg mg' eq i) ?_
  refine congrArg₂ (· + ·) (marked H P Q h mg mg' eq _ _ _ (fun _ => MeasurableSet.univ)
    (fun _ => MeasurableSet.univ) (fun _ _ _ _ => Iff.rfl)) ?_
  let e := Equiv.prodCongr (Equiv.refl (Fin U.stages)) (reindex r)
  rw [←e.sum_comp]
  exact Finset.sum_congr rfl fun i _ => stage_cost H P Q h mg mg' eq a both _ _ _ i.2

variable {q : ℕ} {hq : 0<q} {A : Calibration q} {mix : ℝ}
    {E : Lax641446.ScoreWriters.Tests A mix} {I : Type}
    (B : Plan (A.funding hq) A.common.queries)
    {V : Menu (Option I) (fun F => (E F).bits) A.common.queries}

/--
---
conclusion: Lax641446.MatchedPrices.invariant
---
Use the assignment relation given by the two public arrays.
The menu preserves all marking thresholds. The coupling theorems
supply both the original and the forced laws required for transfer.
-/
theorem invariant (D : Shared I E V) [Fintype I] :
    Invariant V (Copies B.history) (family B D) := by
  constructor
  · intro F z
    exact (Lax641446.SplitPrices.costs B F V (D.ix F) (E F).sampler (D.law F)).finite z
  · intro F z G t same g g' mg mg' eq
    obtain ⟨r,a,align⟩ := D.match_modes F G
    apply Lax641446.MatchedPrices.transfer B (E F).sampler (E G).sampler a (Lax641446.FiniteLaws.partners _ _ same)
      (L:=given B F V (D.ix F) z) (K:=given B G V (D.ix G) t) _ mg mg' eq
    exact ⟨Lax641446.WorldCoupling.normal B V _ _ r z t align same,
      fun pre s post e _ pos slot req => Lax641446.WorldCoupling.replacement B V _ _ r z t align same
        (E F).sampler (E G).sampler pre s post e pos slot req⟩

theorem numbered {I J : Type} [Fintype I] [Fintype J] {bits : Formula → ℕ}
    (V : Menu I bits k) (K : Family V J) (C : ∀ F, Cost (bits F)) (h : Invariant V J K)
    (hs : ∀ F, ∃ r : Fintype (Seed V J F), @Splits (bits F) (Seed V J F) r (C F) (K F)) {a : ℕ}
    (fit : Fintype.card (Slots J I × Fin k)≤a) :
    ∃ T, ∀ F g, Test g → C F g=Lax641446.HistoryKernel.average V J fit T F g := by
  obtain ⟨T,t⟩ := Lax641446.FiniteLaws.numerical V J K h fit
  refine ⟨T,fun F g mg => ?_⟩
  have e : Splits (C F) (K F) := by
    let s := (inferInstance : Fintype (Seed V J F))
    obtain ⟨r,hr⟩ := hs F
    have same : r=s := Subsingleton.elim _ _
    rw [same] at hr
    exact hr
  exact (e.eq g mg).trans (t F g mg)

/--
---
conclusion: Lax641446.MatchedPrices.numerical
---
Select one finite numerical law per pattern. Averaging its
local score tables first recovers the conditional cost and then
the total cost of every non-refresh comparison.
-/
theorem numerical (D : Shared I E V) [Fintype I] {a : ℕ}
    (fit : Fintype.card (Slots (Copies B.history) (Option I) × Fin A.common.queries)≤a) :
    ∃ T, ∀ F g, Test g → total B (Lax641446.HistoryPrices.original B (E F).sampler) g =
      Lax641446.HistoryKernel.average V (Copies B.history) fit T F g := by
  exact numbered V (Lax641446.MatchedPrices.family B D)
    (fun F => total B (Lax641446.HistoryPrices.original B (E F).sampler))
    (Lax641446.MatchedPrices.invariant B D) (fun F => ⟨_,Lax641446.SplitPrices.costs B F V (D.ix F) (E F).sampler (D.law F)⟩) fit

end
end Lax641446Proofs.MatchedPrices
