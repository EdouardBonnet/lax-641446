import Lax641446.StageComparisons
import Lax641446Proofs.ProjectionBudget
import Lax641446Proofs.ForcedBudget

namespace Lax641446Proofs.StageComparisons
open MeasureTheory Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.ScoreHistory Lax641446.ScoreTestParameters
open Lax641446.FormulaSchedule Lax641446.GapReduction Lax641446.RoundedScores Lax641446.FiniteWeights
open Lax641446.ExteriorSelection Lax641446.ComparisonTemplates Lax641446.StageComparisons
open scoped Classical
noncomputable section
variable {q b k : ℕ} {U : Parameters} {M : Tests b}

private theorem bounds (x y z t : ℝ) : let B := |x|+|y|+|z|+|t|; x≤B ∧ y≤B ∧ z≤B ∧ t≤B := by
  dsimp only; constructor <;> [skip; constructor <;> [skip; constructor]] <;> linarith [abs_nonneg x,abs_nonneg y,abs_nonneg z,abs_nonneg t,le_abs_self x,le_abs_self y,le_abs_self z,le_abs_self t]

private theorem rooms (x y z t : ℝ) (R : ℕ) (h : ⌈x⌉₊+⌈y⌉₊+⌈z⌉₊+⌈t⌉₊≤R) :
    x≤R ∧ y≤R ∧ z≤R ∧ t≤R := by
  have one (v : ℝ) (le : ⌈v⌉₊≤R) := (Nat.le_ceil v).trans (by exact_mod_cast le : (⌈v⌉₊:ℝ)≤R)
  exact ⟨one x (by omega),one y (by omega),one z (by omega),one t (by omega)⟩

theorem realized_raw (hq : 0<q) (A : Calibration q) (H : Plan (A.funding hq) A.common.queries)
    {mix : ℝ} {F : Formula} (E : Presentation A.common mix (lower q) (upper q) (clip q) F)
    (before : List StageChoice) (S : StageChoice) (later : List StageChoice) (split : H.choices.reverse=before++S::later)
    (form : Form E.M) (a R : ℕ) (fit : endSize A.common.queries 0 H.history+endSize A.common.queries 0 H.history≤a)
    (room : radius H before S≤R) : ∃ V : Scheme E.bits a, Lax641446.HistoryPrices.Accounts V
      (Lax641446.HistoryPrices.stage H (Lax641446.HistoryPrices.original H E.sampler) before S later form) ∧
      V.bounded R ∧ V.raw (fun _ _ => 1)≤capacity H before S ∧
    (∀ w, Lax641446.PrimitiveFamily.Perfect E.D w → V.raw (fun X Y => |X w-Y w|)≤(A.funding hq).budget) ∧
    ∀ h : Score E.bits → Bool, Measurable h → ∀ ν : ℝ, V.raw (fun X Y => disagree (h X) (h Y))≤T q*ν → controls H E.sampler before S later form h ν := by
  let P := A.funding hq
  let j := before.length
  let J := 2^(endSize A.common.queries 0 (before.map live))
  let force := Lax641446.ForcedHistory.bound H.history (live S)
  have R₀ := rooms ((⌈Lax641446.CumulativeComparison.radius H j⌉₊:ℝ)+H.radius (j+1)) (Lax641446.HistoryProjection.limit H j (live S))
    (force+Lax641446.HistoryNoise.budget H.history H.radius j) (force+Lax641446.HistoryNoise.budget H.history H.radius (j+1)) R room
  have W := bounds (P.T/P.marked J S*Lax641446.HistoryVariation.cells H j*(15/(8*H.radius (j+1))))
    (P.T*P.stages*((J:ℝ)*(15/(8*H.radius j)))) (P.T/(P.e*P.p*(S.scale:ℝ)^2)) (P.T/((S.scale:ℝ)*P.Δ/(2:ℝ)^J))
  cases form with
  | none =>
    obtain ⟨eq,cnt,V,rep,bd,mass,tr,low⟩ := Lax641446Proofs.HistoryMarks.compare_raw H E.sampler E.D E.source before S later split E.modes_eq.symm E.hit_eq.symm A.common.least_one E.floor a R fit R₀.1
    have e : Lax641446.HistoryPrices.Accounts V
        (Lax641446.HistoryPrices.stage H (Lax641446.HistoryPrices.original H E.sampler) before S later none) := by
      simp only [Lax641446.HistoryPrices.stage,dif_pos eq,dif_pos cnt,Lax641446.HistoryPrices.original]
      exact rep
    exact ⟨V,e,bd,mass.trans W.1,tr,fun h mh ν hh => ⟨eq,cnt,(low h mh).trans hh⟩⟩
  | some f =>
    cases f with
    | inl dropBatch =>
      obtain ⟨eq,small,V,rep,bd,mass,tr,low⟩ := Lax641446Proofs.ProjectionBudget.stage_raw H E.sampler before S later split dropBatch a R fit R₀.2.1
      have e : Lax641446.HistoryPrices.Accounts V
          (Lax641446.HistoryPrices.stage H (Lax641446.HistoryPrices.original H E.sampler) before S later (some (.inl dropBatch))) := by
        simp only [Lax641446.HistoryPrices.stage,dif_pos eq,dif_pos small,Lax641446.HistoryPrices.original]
        exact rep
      exact ⟨V,e,bd,mass.le.trans W.2.1,fun w _ => tr w,fun h mh ν hh => ⟨eq,small,low h mh ν hh⟩⟩
    | inr req =>
      have fitRad (t : ℕ) (mem : t∈[j,j+1]) : force+Lax641446.HistoryNoise.budget H.history H.radius t≤R := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl
        · exact R₀.2.2.1
        · exact R₀.2.2.2
      obtain ⟨eq,pos,cnt,V,rep,_,bd,mass,tr,low⟩ := Lax641446Proofs.ForcedBudget.stage_raw H E.sampler before S later split req a R fit fitRad
      have cap : P.T/Lax641446.ForcedBudget.allowance P J S req ≤ capacity H before S := by
        cases req with
        | none => exact W.2.2.1
        | some m => exact W.2.2.2
      have e : Lax641446.HistoryPrices.Accounts V
          (Lax641446.HistoryPrices.stage H (Lax641446.HistoryPrices.original H E.sampler) before S later (some (.inr req))) := by
        simp only [Lax641446.HistoryPrices.stage,dif_pos eq,dif_pos (And.intro pos cnt),Lax641446.HistoryPrices.original]
        exact rep
      exact ⟨V,e,bd,mass.le.trans cap,fun w _ => tr w,fun h mh ν hh => ⟨eq,pos,cnt,low h mh ν hh⟩⟩

/--
---
conclusion: Lax641446.StageComparisons.realized
---
Each local sampler uses the same padded list length. The maximum score
range and the four possible mass bounds depend only on the stage.
Apply the marked comparison to the formula's primitive witness, the
two funded gradient comparisons to the ordinary history, and the
shared or fixed-endpoint comparison to its rebuilt law.
-/
theorem realized (hq : 0<q) (A : Calibration q) (H : Plan (A.funding hq) A.common.queries)
    {mix : ℝ} {F : Formula} (E : Presentation A.common mix (lower q) (upper q) (clip q) F)
    (before : List StageChoice) (S : StageChoice) (later : List StageChoice) (split : H.choices.reverse=before++S::later)
    (form : Form E.M) (a R : ℕ) (fit : endSize A.common.queries 0 H.history+endSize A.common.queries 0 H.history≤a)
    (room : radius H before S≤R) : ∃ V : Scheme E.bits a, V.bounded R ∧ V.raw (fun _ _ => 1)≤capacity H before S ∧
    (∀ w, Lax641446.PrimitiveFamily.Perfect E.D w → V.raw (fun X Y => |X w-Y w|)≤(A.funding hq).budget) ∧
    ∀ h : Score E.bits → Bool, Measurable h → ∀ ν : ℝ, V.raw (fun X Y => disagree (h X) (h Y))≤T q*ν → controls H E.sampler before S later form h ν := by
  obtain ⟨V,_,rest⟩ := realized_raw hq A H E before S later split form a R fit room
  exact ⟨V,rest⟩

end
end Lax641446Proofs.StageComparisons
