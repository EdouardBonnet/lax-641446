import Lax641446.RoundedScores
import Mathlib.Tactic

namespace Lax641446Proofs.RoundedScores

open MeasureTheory Lax641446.RoundedScores Lax641446.NumericalExperiments Lax641446.ScoreTables
open Lax641446.FiniteWeights Lax641446.KeyGraphs Lax641446.ThresholdCuts

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open Lax641446.ScoreKeys

private theorem measurable_grid {b k : ℕ} (C : Coding b k) : Measurable C.round :=
  (measurable_of_finite C.number).comp (Lax641446.ScoreKeys.measurable_round 0 (grid_spec _ _ C.positive).1)

private theorem accurate {b k : ℕ} (C : Coding b k) (s : Cube b → ℝ) (localScore : C.Local s) (w : Cube b) :
    |C.value (C.round s) w - s w| ≤ C.error := by
  obtain ⟨⟨names,f,rfl⟩,bounded⟩ := localScore
  unfold Coding.value Coding.round Coding.error
  rw [Equiv.symm_apply_apply,round_local]
  exact (grid_spec C.radius C.mesh C.positive).2 _ (bounded w)

private theorem demand_error (X : Source) (w : Assignment X.bits) (s : Fin X.demand.seeds) :
    ∀ᵐ x ∂(X.demand.law (X.demand.pattern s)),
      |X.value (X.round (X.demandScore s x)) w - X.demandScore s x w| ≤ X.error :=
  (X.demand_local s).mono (fun _ h => accurate X.coding _ h w)

private theorem comparison_error (X : Source) (w : Assignment X.bits) (s : Fin X.comparison.seeds) :
    ∀ᵐ x ∂(X.comparison.law (X.comparison.pattern s)),
      |X.value (X.round (X.first s x)) w - X.first s x w| ≤ X.error ∧
      |X.value (X.round (X.second s x)) w - X.second s x w| ≤ X.error :=
  (X.comparison_local s).mono (fun _ h => ⟨accurate X.coding _ h.1 w,accurate X.coding _ h.2 w⟩)

private theorem oriented (T : Tables) (weight : Fin (T.keys*T.keys) → ℝ)
    (f : Fin T.keys → Fin T.keys → ℝ) (diag : ∀ i, f i i = 0) :
    ∑ i, ∑ j, T.combine weight i j*f i j = ∑ z, weight z *
      (f (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2 + f (finProdFinEquiv.symm z).2 (finProdFinEquiv.symm z).1) := by
  let w (i j : Fin T.keys) := weight (finProdFinEquiv (i,j))
  have entry (i j : Fin T.keys) : T.combine weight i j*f i j = w i j*f i j + w j i*f i j := by
    by_cases h : i=j
    · subst j; simp [diag]
    · simp [Tables.combine,w,h,add_mul]
  have flip : (∑ i, ∑ j, w j i*f i j) = ∑ i, ∑ j, w i j*f j i := Finset.sum_comm
  let g (z : Fin (T.keys*T.keys)) := weight z *
    (f (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2 + f (finProdFinEquiv.symm z).2 (finProdFinEquiv.symm z).1)
  have idx := Equiv.sum_comp (finProdFinEquiv (m:=T.keys) (n:=T.keys)) g
  simp only [Fintype.sum_prod_type,g,Equiv.symm_apply_apply,mul_add,Finset.sum_add_distrib] at idx
  simpa only [entry,mul_add,Finset.sum_add_distrib,flip,w] using idx

private theorem average_congr {k : ℕ} (D : Template k) {f g : Fin D.seeds → (Fin D.dimension → ℝ) → ℝ}
    (same : ∀ s, ∀ᵐ x ∂(D.law (D.pattern s)), f s x=g s x) : D.average f = D.average g :=
  Finset.sum_congr rfl (fun s _ => congrArg ((D.seed s : ℝ) * ·) (integral_congr_ae (same s)))

private theorem average_le {k : ℕ} (D : Template k) {f g : Fin D.seeds → (Fin D.dimension → ℝ) → ℝ}
    (hf : ∀ s, Integrable (f s) (D.law (D.pattern s))) (hg : ∀ s, Integrable (g s) (D.law (D.pattern s)))
    (le : ∀ s, ∀ᵐ x ∂(D.law (D.pattern s)), f s x ≤ g s x) : D.average f ≤ D.average g := by
  apply Finset.sum_le_sum
  intro s _
  exact mul_le_mul_of_nonneg_left (integral_mono_ae (hf s) (hg s) (le s)) (by exact_mod_cast D.nonnegative s)

private theorem simple_int {k : ℕ} (D : Template k) (u : Fin k → ℝ) (s : Fin D.seeds) :
    Integrable (fun x => u (D.result s x)) (D.law (D.pattern s)) := by
  let μ := D.law (D.pattern s)
  let _: IsFiniteMeasure μ := D.finite _
  have hm : Measurable (D.result s) := (measurable_of_finite (D.key s)).comp (D.measurable _)
  exact (Integrable.of_finite (μ := μ.map (D.result s)) (f:=u)).comp_measurable hm

private theorem tail_transfer (X : Source) (w : Assignment X.bits) (P Q : ℝ → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : MeasurableSet {x | P x}) (transfer : ∀ a b : ℝ, |b-a| ≤ X.error → P a → Q b) :
    X.demand.average (fun s x => if P (X.demandScore s x w) then 1 else 0) ≤
      ∑ i ∈ tail (fun i => X.value i w) Q, X.demand.experiment.law i := by
  let D := X.demand
  let u (i : Fin X.keys) : ℝ := if Q (X.value i w) then 1 else 0
  have f (s : Fin D.seeds) : Integrable (fun x => if P (X.demandScore s x w) then (1:ℝ) else 0)
      (D.law (D.pattern s)) := by
    let _: IsFiniteMeasure (D.law (D.pattern s)) := D.finite _
    let E := {x | P (X.demandScore s x w)}
    have h : MeasurableSet E := ((measurable_pi_apply w).comp (X.demand_measurable s)) hP
    have same : (fun x => if P (X.demandScore s x w) then (1:ℝ) else 0) = E.indicator (fun _ => 1) := by
      funext x
      by_cases h : x ∈ E
      · simp only [Set.indicator_of_mem h,if_pos (show P (X.demandScore s x w) from h)]
      · simp only [Set.indicator_of_notMem h,if_neg (show ¬P (X.demandScore s x w) from h),Pi.zero_apply]
    rw [same]
    exact (integrable_const (μ := D.law (D.pattern s)) (1:ℝ)).indicator h
  have le := average_le D f (simple_int D u) (fun s => by
    filter_upwards [X.demand_key s,demand_error X w s] with x eq err
    change (if P (X.demandScore s x w) then (1:ℝ) else 0) ≤ if Q (X.value (X.demand.result s x) w) then 1 else 0
    rw [← eq]
    by_cases yes : P (X.demandScore s x w)
    · simp [yes,transfer _ _ err yes]
    · simp [yes]; split <;> norm_num)
  rw [D.integrate u] at le
  simpa [D,u,tail,Finset.sum_filter,mul_ite] using le

private theorem symmetric_cost (X : Source) (w : Assignment X.bits) :
    matrixTotal (fun i j => X.tables.raw i j * |X.value i w-X.value j w|) =
    X.comparison.average (fun s x => let p := finProdFinEquiv.symm (X.comparison.result s x)
                                    |X.value p.1 w-X.value p.2 w|) := by
  let a (i j : Fin X.keys) := |X.value i w-X.value j w|
  let test (z : Fin (X.keys*X.keys)) := a (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2
  change _ = X.comparison.average (fun s x => test (X.comparison.result s x))
  rw [X.comparison.integrate test]
  change (∑ i, ∑ j, X.tables.combine X.comparison.experiment.law i j*a i j)/2 = _
  rw [oriented X.tables X.comparison.experiment.law a (by intro i; simp [a])]
  have twice (z : Fin (X.keys*X.keys)) : a (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2 +
      a (finProdFinEquiv.symm z).2 (finProdFinEquiv.symm z).1 = test z*2 := by
    simp only [a,test]; rw [abs_sub_comm (X.value (finProdFinEquiv.symm z).2 w)]; ring
  simp only [twice,← mul_assoc,← Finset.sum_mul]
  ring

private theorem rounded_cost (X : Source) (w : Assignment X.bits) :
    matrixTotal (fun i j => X.tables.raw i j*|X.value i w-X.value j w|) ≤
      X.comparison.average (fun s x => |X.first s x w-X.second s x w|) + 1 := by
  let D := X.comparison
  let dist (p : Fin (X.keys*X.keys)) := |X.value (finProdFinEquiv.symm p).1 w-X.value (finProdFinEquiv.symm p).2 w|
  let truth (s : Fin D.seeds) (x : Fin D.dimension → ℝ) := |X.first s x w-X.second s x w|
  have fin (s) : IsFiniteMeasure (D.law (D.pattern s)) := D.finite _
  have hi (s) : Integrable (fun x => truth s x + 2*X.error) (D.law (D.pattern s)) := by
    let _ := fin s
    exact (X.integrable_cost w s).add (integrable_const _)
  have le := average_le D (simple_int D dist) hi (fun s => by
    filter_upwards [X.pair_key s,comparison_error X w s] with x eq err
    change |X.value (finProdFinEquiv.symm (X.comparison.result s x)).1 w - X.value (finProdFinEquiv.symm (X.comparison.result s x)).2 w| ≤ _
    rw [← eq,Equiv.symm_apply_apply]
    have t₁ := abs_sub_le (X.value (X.round (X.first s x)) w) (X.first s x w) (X.second s x w)
    have t₂ := abs_sub_le (X.value (X.round (X.first s x)) w) (X.second s x w) (X.value (X.round (X.second s x)) w)
    rw [abs_sub_comm (X.second s x w) (X.value (X.round (X.second s x)) w)] at t₂
    change _ ≤ |X.first s x w-X.second s x w| + 2*X.error
    linarith [err.1,err.2])
  have add : D.average (fun s x => truth s x+2*X.error) = D.average truth + 2*X.error*D.average (fun _ _ => 1) := by
    have split (s : Fin D.seeds) : (∫ x, truth s x + 2*X.error ∂(D.law (D.pattern s))) =
        (∫ x, truth s x ∂(D.law (D.pattern s))) + 2*X.error*(∫ _, (1:ℝ) ∂(D.law (D.pattern s))) := by
      let _ := fin s
      rw [integral_add (X.integrable_cost w s) (integrable_const _)]
      simp [integral_const,smul_eq_mul,mul_comm,truth,D]
    simp only [Template.average,split,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro s _; ring
  rw [symmetric_cost]
  rw [add] at le
  exact le.trans (add_le_add_right X.budget _)

/--
---
conclusion: Lax641446.RoundedScores.Source.positive_transfer
---
Evaluate the rounded keys at the same perfect assignment. The two original tails at
$1/4$ and $-1/4$ remain outside the interval with endpoints $-1/8$ and $1/8$.
The triangle inequality adds at most twice the grid error per comparison, at most 1 in total.
-/
theorem positive_transfer (X : Source) (yes : X.Perfect) : X.tables.Yes := by
  obtain ⟨w,hi,lo,cost⟩ := yes
  refine ⟨fun i => X.value i w,hi.trans ?_,lo.trans ?_,(rounded_cost X w).trans (by linarith)⟩
  · exact tail_transfer X w (fun a => (1:ℝ)/4 ≤ a) (fun b => 1/8 ≤ b) measurableSet_Ici
      (fun a b e h => by have := (abs_le.mp e).1; linarith [X.fine])
  · exact tail_transfer X w (fun a => a ≤ -(1:ℝ)/4) (fun b => b ≤ -((1:ℝ)/8)) measurableSet_Iic
      (fun a b e h => by have := (abs_le.mp e).2; linarith [X.fine])

/--
---
conclusion: Lax641446.RoundedScores.Source.negative_transfer
---
Compose a key coloring with the same measurable rounding map for both endpoints and
for demand. Its mean and expected disagreement are exactly the finite sums. Combining
the two orientations of every off-diagonal pair preserves the cut cost.
-/
theorem negative_transfer (X : Source) (κ : ℕ) (no : X.Rejects κ) : X.tables.No κ := by
  intro h hv
  let lookup (B : Score X.bits) := h (X.round B)
  have mean : X.demand.average (fun s x => indicator (lookup (X.demandScore s x))) = mass X.demand.experiment.law h := by
    refine (average_congr X.demand (g := fun s x => indicator (h (X.demand.result s x))) (fun s => ?_)).trans (X.demand.integrate (fun i => indicator (h i)))
    filter_upwards [X.demand_key s] with x eq; simp [lookup,eq]
  let val (p : Fin (X.keys*X.keys)) := disagree (h (finProdFinEquiv.symm p).1) (h (finProdFinEquiv.symm p).2)
  have cost : X.comparison.average (fun s x => disagree (lookup (X.first s x)) (lookup (X.second s x))) =
      keyCut X.tables.raw h := by
    refine (average_congr X.comparison (g := fun s x => val (X.comparison.result s x)) (fun s => ?_)).trans
      ((X.comparison.integrate val).trans ?_)
    · filter_upwards [X.pair_key s] with x eq; simp only [val,← eq,lookup,Equiv.symm_apply_apply]
    · symm
      unfold keyCut Tables.raw
      rw [oriented X.tables X.comparison.experiment.law (fun i j => forward (h i) (h j)) (by intro i; cases h i <;> simp [forward])]
      have signs (a b : Bool) : forward a b+forward b a = disagree a b := by cases a <;> cases b <;> simp [disagree,forward]
      simp only [signs,val]
  have gap := no lookup ((measurable_of_finite h).comp (measurable_grid X.coding))
  dsimp only at gap
  rw [mean,cost] at gap
  exact gap hv

end
end Lax641446Proofs.RoundedScores
