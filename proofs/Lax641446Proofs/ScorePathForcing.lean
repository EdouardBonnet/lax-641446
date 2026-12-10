import Lax641446.ScorePathForcing
import Mathlib.Tactic

namespace Lax641446Proofs.ScorePathForcing
open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.PrefixLaws
open scoped BigOperators Classical
noncomputable section

/--
---
conclusion: Lax641446.ScorePathForcing.force
---
Separate the selected trial from all its other coordinates. On each
remaining tuple the requested tag is fixed. The forced integrand is
constant over the removed coordinate, whereas in the weighted ordinary
law only that tag survives and its weight cancels the denominator.
-/
theorem force {n : ℕ} {T : Type} [Fintype T] (P : Fin (n+1) → Law T) (i : Fin (n+1))
    (choose : (Fin n → T) → T) (β : ℝ) (hb : 0<β) (chance : ∀ y, (P i).weight (choose y)=β)
    (state : (Fin (n+1) → T) → ℝ) :
    mean (sampled P) (fun x => state (i.insertNth (choose (i.removeNth x)) (i.removeNth x))) =
      mean (sampled P) (fun x => if x i=choose (i.removeNth x) then state x/β else 0) := by
  let e := Fin.insertNthEquiv (fun _ : Fin (n+1) => T) i
  let w (y : Fin n → T) := ∏ j, (P (i.succAbove j)).weight (y j)
  have split (f : (Fin (n+1) → T) → ℝ) :
      mean (sampled P) f=∑ y : Fin n → T, w y * ∑ t : T, (P i).weight t*f (i.insertNth t y) := by
    unfold mean
    rw [←e.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    change (∏ j,(P j).weight (i.insertNth (α:=fun _ => T) t y j))*f (i.insertNth t y)=_
    rw [Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,w]
    ring
  rw [split,split]
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  simp only [Fin.removeNth_insertNth,Fin.insertNth_apply_same]
  rw [←Finset.sum_mul,(P i).total,one_mul]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,chance]
  field_simp

private theorem sum_marked {I : Type} [Fintype I] (marked : Finset I) (f : I → ℝ) :
    (∑ z, if z∈marked then f z else 0)=∑ z∈marked, f z := by
  rw [←Finset.sum_filter]; simp

/--
---
conclusion: Lax641446.ScorePathForcing.defect
---
Outside the marked cells the match multiplier is at most 2. On each
marked cell the unoriented defect is at most twice the absolute
gradient and the match frequency is at most 1. Add the pointwise bounds.
-/
theorem defect {I : Type} [Fintype I] (marked : Finset I) (K σ : I → ℝ)
    (sign : ∀ z, |σ z|≤1) (β freq : ℝ) (positive : 0<β) (nonnegative : 0≤freq) (unit : freq≤1)
    (good : ∀ z, z∉marked → freq≤2*β) :
    (∑ z, (|K z|-σ z*K z))*(freq/β) ≤
      2*(∑ z, (|K z|-σ z*K z))+(2/β)*∑ z∈marked, |K z| := by
  let d (z : I) := |K z|-σ z*K z
  have both (z : I) : 0≤d z ∧ d z≤2*|K z| := by
    have absK : |σ z*K z|≤|K z| := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (sign z) (abs_nonneg (K z))
    have := abs_le.mp absK
    dsimp [d]; constructor <;> linarith
  change (∑ z, d z)*(freq/β)≤2*(∑ z, d z)+(2/β)*∑ z∈marked,|K z|
  rw [←sum_marked marked,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  by_cases h : z∈marked
  · rw [if_pos h]
    have mul := mul_le_mul (both z).2 (div_le_div_of_nonneg_right unit positive.le) (div_nonneg nonnegative positive.le)
      (mul_nonneg (by norm_num) (abs_nonneg _))
    calc
      _ ≤ 2*|K z| * (1/β) := mul
      _ = (2/β)*|K z| := by ring
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by norm_num) (both z).1)
  · rw [if_neg h,mul_zero,add_zero,mul_comm]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ positive).mpr (good z h)) (both z).1

/--
---
conclusion: Lax641446.ScorePathForcing.hit
---
An unmarked cell uses its empirical hit bound. A marked cell adds at
most its entire absolute gradient divided by the match probability.
-/
theorem hit {I : Type} [Fintype I] (marked : Finset I) (K freq : I → ℝ)
    (β p : ℝ) (positive : 0<β) (hp : 0≤p) (unit : ∀ z, freq z≤1)
    (good : ∀ z, z∉marked → freq z≤2*β*p) :
    (∑ z, |K z| *(freq z/β))≤2*p*(∑ z, |K z|)+(1/β)*∑ z∈marked, |K z| := by
  rw [←sum_marked marked,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  by_cases h : z∈marked
  · rw [if_pos h,mul_comm |K z|]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (unit z) positive.le) (abs_nonneg _)).trans
      (le_add_of_nonneg_left (by positivity))
  · rw [if_neg h,mul_zero,add_zero,mul_comm |K z|]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ positive).mpr (by linarith [good z h])) (abs_nonneg _)

end
end Lax641446Proofs.ScorePathForcing
