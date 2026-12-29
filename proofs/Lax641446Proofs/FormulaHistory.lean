import Lax641446.HistoryPrices
import Lax641446Proofs.ScoreIntegrals
import Lax641446.FormulaHistory
import Lax641446Proofs.FiniteWeights
import Lax641446Proofs.CumulativeComparison
import Lax641446Proofs.FormulaCapture
import Lax641446Proofs.FormulaScores

namespace Lax641446Proofs.FormulaHistory
open MeasureTheory Lax641446.ScoreTestParameters Lax641446.FormulaSchedule Lax641446.FundedHistory
open Lax641446.FormulaDemand Lax641446.GapReduction Lax641446.ComparisonTemplates Lax641446.RoundedScores
open Lax641446.ScoreCapture Lax641446.PrimaryScoreCoordinates Lax641446.DemandTemplate Lax641446.FiniteWeights
open Lax641446.FormulaHistory Lax641446.ScoreHistory
open scoped Classical
noncomputable section

/--
---
conclusion: Lax641446.FormulaHistory.components
---
The components use positive measures and nonnegative rational seed
weights. The integral of a nonnegative observable on any one component
is therefore at most the sum on the common comparison.
-/
theorem components {b a m : ℕ} (hm : 0<m) (S : Fin m → Scheme b a) (i : Fin m)
    (g : Score b → Score b → ℝ) (mg : Measurable (Function.uncurry g)) (nonneg : ∀ x y, 0≤g x y) :
    (S i).raw g≤(combine hm S).raw g := by
  rw [Lax641446Proofs.ComparisonTemplates.sum hm S g mg]
  apply Finset.single_le_sum (fun j _ => ?_) (Finset.mem_univ i)
  exact Finset.sum_nonneg fun t _ => mul_nonneg (by exact_mod_cast (S j).positive t) (integral_nonneg (fun v => nonneg _ _))

theorem on_grid_raw {q : ℕ} (hq : 0<q) (A : Calibration q) (H : Plan (A.funding hq) A.common.queries)
    {mix : ℝ} {F : Formula} (E : Presentation A.common mix (lower q) (upper q) (clip q) F)
    (G : Grid E.bits A.common.queries (scales H))
    (fit : Lax641446.ScoreHistory.endSize A.common.queries 0 H.history+Lax641446.ScoreHistory.endSize A.common.queries 0 H.history≤G.coding.arity)
    (room : ∀ j : Fin A.stages, Lax641446.CumulativeComparison.radius H j≤G.coding.radius) :
    ∃ U : Scheme E.bits G.coding.arity, Lax641446.HistoryPrices.Accounts U
      (fun g => (Lax641446.ResamplingLaw.formula hq A H E G).raw g +
        ∑ j : Fin A.stages, Lax641446.HistoryPrices.cumulative H j (Lax641446.CumulativeComparison.law H E.sampler) g) ∧
      U.bounded G.coding.radius ∧ U.raw (fun _ _ => 1)=mass hq A ∧
      (∀ w, Lax641446.PrimitiveFamily.Perfect E.D w → U.raw (fun X Y => |X w-Y w|)<2) ∧
      ∀ h : Score E.bits → Bool, Measurable h →
        U.raw (fun X Y => disagree (h X) (h Y))≤T q*variance E G h → Estimates H E h (variance E G h) := by
  let P := A.funding hq
  let U₀ := Lax641446.ResamplingLaw.formula hq A H E G
  obtain ⟨b₀,ma₀,c₀⟩ := Lax641446Proofs.ResamplingLaw.calibrated hq A H E G
  have instances (j : Fin A.stages) := Lax641446Proofs.CumulativeComparison.realized H E.sampler j j.isLt G.coding.arity
    G.coding.radius fit (room j)
  choose V rep bounds weights cost count dim using instances
  let C : Fin (A.stages+1) → Scheme E.bits G.coding.arity := Fin.cases U₀ V
  have length : 0<A.stages+1 := Nat.succ_pos _
  let U := combine length C
  have ub : U.bounded G.coding.radius := Lax641446Proofs.ComparisonTemplates.bounded_sum length C _ (fun i =>
    Fin.cases (motive:=fun i => (C i).bounded G.coding.radius) b₀ bounds i)
  have total : U.raw (fun _ _ => 1)=mass hq A := by
    rw [Lax641446Proofs.ComparisonTemplates.sum length C _ measurable_const,Fin.sum_univ_succ]
    change U₀.raw _ + ∑ j, (V j).raw _ = _
    simp only [weights,ma₀,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Lax641446.FormulaHistory.mass,U₀]
  have witness (w : Assignment E.bits) (good : Lax641446.PrimitiveFamily.Perfect E.D w) : U.raw (fun X Y => |X w-Y w|)<2 := by
    let g := fun X Y : Score E.bits => |X w-Y w|
    have mg : Measurable (Function.uncurry g) := continuous_abs.measurable.comp (((measurable_pi_apply w).comp measurable_fst).sub ((measurable_pi_apply w).comp measurable_snd))
    have each j : (V j).raw g≤P.budget/2 := by
      have eq : g=(fun X Y : Score E.bits => |Y w-X w|) := by funext X Y; exact abs_sub_comm ..
      rw [eq]; exact cost j w
    have small := (Lax641446Proofs.ScoreFunding.total P).2
    have pos : 0≤P.budget := by dsimp [Lax641446.ScoreFunding.Parameters.budget]; positivity
    have mpos : 0≤(P.stages:ℝ)*P.budget := mul_nonneg (Nat.cast_nonneg _) pos
    have less : (P.stages:ℝ)*(P.budget/2)<1 := by nlinarith [mul_nonneg mpos (Nat.cast_nonneg P.modes)]
    change U.raw g<2
    rw [Lax641446Proofs.ComparisonTemplates.sum length C _ mg,Fin.sum_univ_succ]
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
    exact (add_lt_add_of_lt_of_le (c₀ w good) sum).trans_le (by change 1+P.stages*(P.budget/2)≤2; linarith)
  refine ⟨U,?_,ub,total,witness,?_⟩
  · intro g mg
    rw [ComparisonTemplates.sum length C g mg.1,Fin.sum_univ_succ]
    refine congrArg (fun z => U₀.raw g+z) (Finset.sum_congr rfl fun j _ => ?_)
    have := (CumulativeComparison.supported H E.sampler j _ (room j)).1
    exact rep j g mg.1 (ScoreIntegrals.integrable _ mg
      (CumulativeComparison.measurable_pair H E.sampler j false)
      (CumulativeComparison.measurable_pair H E.sampler j true))
  intro h mh low
  let g := fun X Y : Score E.bits => disagree (h X) (h Y)
  have mg : Measurable (Function.uncurry g) := (measurable_of_finite (Function.uncurry disagree)).comp ((mh.comp measurable_fst).prodMk (mh.comp measurable_snd))
  have each (i : Fin (A.stages+1)) := (components length C i g mg (fun _ _ => Lax641446Proofs.FiniteWeights.disagree_nonneg _ _)).trans low
  exact ⟨Lax641446Proofs.FormulaCapture.captured hq A H E G h mh (each 0),
    fun j => Lax641446Proofs.CumulativeComparison.transfer H E.sampler j (V j) (rep j) h mh _ (each j.succ)⟩

/--
---
conclusion: Lax641446.FormulaHistory.on_grid
---
On any grid large enough for all terminal lists and cumulative radii,
sum the refresh and cumulative comparisons. Their masses add, their
truth costs fit the bound, and each nonnegative lookup cost is bounded
by their total.
-/
theorem on_grid {q : ℕ} (hq : 0<q) (A : Calibration q) (H : Plan (A.funding hq) A.common.queries)
    {mix : ℝ} {F : Formula} (E : Presentation A.common mix (lower q) (upper q) (clip q) F)
    (G : Grid E.bits A.common.queries (scales H))
    (fit : Lax641446.ScoreHistory.endSize A.common.queries 0 H.history+Lax641446.ScoreHistory.endSize A.common.queries 0 H.history≤G.coding.arity)
    (room : ∀ j : Fin A.stages, Lax641446.CumulativeComparison.radius H j≤G.coding.radius) :
    ∃ U : Scheme E.bits G.coding.arity, U.bounded G.coding.radius ∧ U.raw (fun _ _ => 1)=mass hq A ∧
      (∀ w, Lax641446.PrimitiveFamily.Perfect E.D w → U.raw (fun X Y => |X w-Y w|)<2) ∧
      ∀ h : Score E.bits → Bool, Measurable h →
        U.raw (fun X Y => disagree (h X) (h Y))≤T q*variance E G h → Estimates H E h (variance E G h) := by
  obtain ⟨V,_,rest⟩ := on_grid_raw hq A H E G fit room
  exact ⟨V,rest⟩

/--
---
conclusion: Lax641446.FormulaHistory.family
---
The common grid accommodates both terminal lists and all cumulative
radii. Sum the refresh form and one numerical comparison for every
stage. Their exact weights determine the rounding budget. The witness
costs sum to less than two. Nonnegativity bounds each individual cost
by the total, yielding simultaneous resampling and history estimates.
-/
theorem family {q : ℕ} (hq : 0<q) (A : Calibration q) (H : Plan (A.funding hq) A.common.queries) :
    ∃ a R m : ℕ, ∀ {mix : ℝ} {F : Formula} (E : Presentation A.common mix (lower q) (upper q) (clip q) F),
      ∃ (G : Grid E.bits A.common.queries (scales H)) (U : Scheme E.bits G.coding.arity)
        (D : Lax641446.FormulaScores.Certificate E G U) (fine : 2*G.coding.error*U.raw (fun _ _ => 1)≤1),
        G.coding.arity=a ∧ G.coding.radius=R ∧ G.coding.mesh=m ∧ U.raw (fun _ _ => 1)=mass hq A ∧
        (∀ w, Lax641446.PrimitiveFamily.Perfect E.D w → U.raw (fun X Y => |X w-Y w|)<2) ∧
        (Satisfiable F → Lax641446.TruthSlots.Positive (Lax641446.FormulaScores.source E G U D fine)) ∧
        ∀ h : Score E.bits → Bool, Measurable h →
          U.raw (fun X Y => disagree (h X) (h Y))≤T q*variance E G h → Estimates H E h (variance E G h) := by
  let width := endSize A.common.queries 0 H.history
  let rad := Finset.univ.sup (fun j : Fin A.stages => ⌈Lax641446.CumulativeComparison.radius H j⌉₊)
  obtain ⟨a,R,m,ha,hR,grid⟩ := Lax641446Proofs.FormulaDemand.grids A.common.queries (scales H) (width+width) rad (mass hq A)
  refine ⟨a,R,m,?_⟩
  intro mix F E
  obtain ⟨G,ga,gr,gm,gf⟩ := grid E.bits
  have room (j : Fin A.stages) : Lax641446.CumulativeComparison.radius H j≤G.coding.radius := by
    rw [gr]
    refine (Nat.le_ceil _).trans (by exact_mod_cast (Finset.le_sup (f:=fun j : Fin A.stages => ⌈Lax641446.CumulativeComparison.radius H j⌉₊) (Finset.mem_univ j)).trans hR)
  obtain ⟨U,ub,total,witness,estimated⟩ := on_grid hq A H E G (ga ▸ ha) room
  have data := Lax641446Proofs.FormulaScores.certify E G U ub
  have fine : 2*G.coding.error*U.raw (fun _ _ => 1)≤1 := total ▸ gf
  refine ⟨G,U,data,fine,ga,gr,gm,total,witness,fun sat => Lax641446Proofs.FormulaScores.positive hq A H E G U data fine sat
    (fun w good => (witness w good).le.trans (by norm_num)),estimated⟩

end
end Lax641446Proofs.FormulaHistory
