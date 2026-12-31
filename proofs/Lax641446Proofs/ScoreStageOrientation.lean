import Lax641446.ScoreStageOrientation
import Lax641446Proofs.GoodScoreStage

namespace Lax641446Proofs.ScoreStageOrientation
open MeasureTheory Lax641446.ScoreStageOrientation
open scoped Classical
noncomputable section

/--
---
conclusion: Lax641446.ScoreStageOrientation.orientation
---
Group the signed fine coordinates by their parents. When the chosen
sign disagrees with the parent sum, twice its distance from the
deleted gradient pays for the loss. The triangle inequality pays for
the difference between the preceding gradient and the parent sums.
-/
theorem orientation {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (parent : I → J) (fine : I → ℝ) (previous deleted : J → ℝ) :
    0 ≤ defect parent fine deleted ∧
    defect parent fine deleted ≤ normOne fine - normOne previous +
      normOne (fun j => group parent fine j - previous j) + 2*normOne (fun j => group parent fine j - deleted j) := by
  have min (a b : ℝ) : direction b*a ≤ |a| := by
    by_cases s : 0 ≤ b
    · simpa [direction,s] using le_abs_self a
    · simpa [direction,s] using neg_le_abs a
  refine ⟨Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (min _ _)),?_⟩
  let v := group parent fine
  have grouped : (∑ j, direction (deleted j)*v j) = ∑ i, direction (deleted (parent i))*fine i := by
    simp only [v,group,Finset.sum_filter,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (parent i)]
    · simp
    · intro j _ neq
      simp [Ne.symm neq]
    · simp
  have per j : |previous j| - direction (deleted j)*v j ≤ |v j-previous j| + 2*|v j-deleted j| := by
    have tri := abs_sub_abs_le_abs_sub (previous j) (v j)
    rw [abs_sub_comm (previous j)] at tri
    have dev : |v j|-direction (deleted j)*v j ≤ 2*|v j-deleted j| := by
      by_cases p : 0 ≤ deleted j <;> by_cases q : 0 ≤ v j
      · simp [direction,p,abs_of_nonneg q]
      · rw [direction,if_pos p,one_mul,abs_of_neg (lt_of_not_ge q)]
        linarith only [neg_le_abs (v j-deleted j),p]
      · rw [direction,if_neg p,neg_one_mul,abs_of_nonneg q]
        linarith only [le_abs_self (v j-deleted j),lt_of_not_ge p]
      · simp [direction,p,abs_of_neg (lt_of_not_ge q)]
    linarith only [tri,dev]
  have sum := Finset.sum_le_sum (s := Finset.univ) fun j _ => per j
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at sum
  rw [defect,Finset.sum_sub_distrib,←grouped]
  unfold normOne
  dsimp only [v] at sum ⊢
  linarith only [sum]

/--
---
conclusion: Lax641446.ScoreStageOrientation.telescope
---
Integrate the pointwise orientation inequality. The successive
variation differences telescope. Summing one preceding-gradient error
and two deleted-gradient errors contributes at most three times the
variance, in addition to the final-stage bound.
-/
theorem telescope {M : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (J : Fin (M+1) → ℕ) (parent : (i : Fin M) → Fin (J i.succ) → Fin (J i.castSucc))
    (K : (i : Fin (M+1)) → Ω → Fin (J i) → ℝ) (deleted : (i : Fin M) → Ω → Fin (J i.castSucc) → ℝ)
    (T ν : ℝ)
    (integrable_norm : ∀ i, Integrable (fun x => normOne (K i x)) μ)
    (integrable_defect : ∀ i, Integrable (fun x => defect (parent i) (K i.succ x) (deleted i x)) μ)
    (last : (∫ x, normOne (K (Fin.last M) x) ∂μ) ≤ T*ν)
    (cost : ∀ (i : Fin M) (p : Ω → Fin (J i.castSucc) → ℝ), (p = K i.castSucc ∨ p = deleted i) →
      let d := fun x => normOne (fun j => group (parent i) (K i.succ x) j - p x j)
      Integrable d μ ∧ (∫ x, d x ∂μ) ≤ ν/M)
    (stages : 0 < M) :
    (∑ i : Fin M, ∫ x, defect (parent i) (K i.succ x) (deleted i x) ∂μ) ≤ (T+3)*ν := by
  let a (j) := ∫ x, normOne (K j x) ∂μ
  have each (i : Fin M) : (∫ x, defect (parent i) (K i.succ x) (deleted i x) ∂μ) ≤
      a i.succ - a i.castSucc + 3*(ν/M) := by
    let diff (p : Ω → Fin (J i.castSucc) → ℝ) (x : Ω) := normOne (fun j => group (parent i) (K i.succ x) j - p x j)
    obtain ⟨h0,e0⟩ := cost i (K i.castSucc) (Or.inl rfl)
    obtain ⟨h1,e1⟩ := cost i (deleted i) (Or.inr rfl)
    let d (x : Ω) := normOne (K i.succ x) - normOne (K i.castSucc x)
    have hd : Integrable d μ := (integrable_norm i.succ).sub (integrable_norm i.castSucc)
    have adj : Integrable (fun x => d x + diff (K i.castSucc) x) μ := hd.add h0
    have ip : Integrable (fun x => (d x + diff (K i.castSucc) x) + 2*diff (deleted i) x) μ := adj.add (h1.const_mul 2)
    have le := integral_mono (integrable_defect i) ip (fun x => (Lax641446.ScoreStageOrientation.orientation (parent i) (K i.succ x) (K i.castSucc x) (deleted i x)).2)
    rw [integral_add adj (h1.const_mul 2),integral_add hd h0,integral_const_mul] at le
    have dval : (∫ x, d x ∂μ) = a i.succ-a i.castSucc := integral_sub (integrable_norm _) (integrable_norm _)
    rw [dval] at le
    change (∫ x, diff (K i.castSucc) x ∂μ) ≤ ν/M at e0
    change (∫ x, diff (deleted i) x ∂μ) ≤ ν/M at e1
    linarith only [le,e0,e1]
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at s
  have cancel : (∑ i : Fin M, a i.succ) - (∑ i : Fin M, a i.castSucc) = a (Fin.last M)-a 0 := by
    linarith only [Fin.sum_univ_succ a,Fin.sum_univ_castSucc a]
  rw [cancel] at s
  have denom : (M:ℝ) ≠ 0 := by exact_mod_cast stages.ne'
  have paid : (M:ℝ)*(3*(ν/M)) = 3*ν := by field_simp
  rw [paid] at s
  have initial : 0 ≤ a 0 := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  change a (Fin.last M) ≤ T*ν at last
  linarith only [s,last,initial]

end
end Lax641446Proofs.ScoreStageOrientation
