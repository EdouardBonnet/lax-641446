import Lax641446.ScoreKeys
import Mathlib.Tactic

namespace Lax641446Proofs.ScoreKeys

open MeasureTheory Lax641446.ScoreKeys
noncomputable section
open scoped Classical

/--
---
conclusion: Lax641446.ScoreKeys.polynomial_count
---
A length-$k$ list uses a bit name or a padding symbol in each position. Its local
truth table has $2^k$ entries. Passing to semantic keys can only decrease the count.
-/
theorem polynomial_count (b k g : ℕ) : Nat.card (Key b k g) ≤ (b+1)^k * g^(2^k) := by
  let f (d : Description b k g) : Key b k g := ⟨evaluate d,⟨d,rfl⟩⟩
  have onto : Function.Surjective f := by
    rintro ⟨v,⟨d,rfl⟩⟩; exact ⟨d,rfl⟩
  have h := Nat.card_le_card_of_surjective f onto
  have opt : Nat.card (Option (Fin b)) = b+1 := by simp [Nat.card_eq_fintype_card]
  have boolean : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  simpa only [Nat.card_prod,Nat.card_fun,opt,Nat.card_fin,boolean] using h

/--
---
conclusion: Lax641446.ScoreKeys.round_local
---
Entrywise rounding composes with evaluation on the listed coordinates. The resulting
table is a description of the rounded function, so normalization returns that function.
-/
theorem round_local {b k g : ℕ} (d : Fin g) (grid : ℝ → Fin g) (names : Names b k) (f : Cube k → ℝ)
    (x : Cube b) : (roundKey d grid (fun w => f (restrictBits names w)) : Key b k g).val x = grid (f (restrictBits names x)) := by
  have h : (fun w => grid (f (restrictBits names w))) ∈ Set.range evaluate :=
    ⟨(names,fun t => grid (f t)),rfl⟩
  simp only [roundKey,Lax641446.ScoreKeys.normalize,dif_pos h]

/--
---
conclusion: Lax641446.ScoreKeys.measurable_round
---
Each coordinate of the rounded truth table is measurable. Both the table space and
the normalized key space are finite. Normalization of fully rounded tables is measurable.
-/
theorem measurable_round {b k g : ℕ} (d : Fin g) {grid : ℝ → Fin g} (hg : Measurable grid) :
    Measurable (roundKey (b:=b) (k:=k) d grid) :=
  (measurable_of_finite (normalize (b:=b) (k:=k) d)).comp
    (measurable_pi_lambda _ (fun w => hg.comp (measurable_pi_apply w)))

/--
---
conclusion: Lax641446.ScoreKeys.grid_spec
---
Round to the nearest multiple of the reciprocal mesh size, resolving ties upwards.
On the chosen interval the rounded index stays in range, and differs from the
scaled input by at most one half.
-/
theorem grid_spec (A m : ℕ) (hm : 0<m) : Measurable (gridIndex A m) ∧
    ∀ x : ℝ, |x| ≤ A → |gridValue A m (gridIndex A m x)-x| ≤ 1/(2*m) := by
  let step (x : ℝ) := (x+A)*m + 1/2
  have measurable : Measurable step := by unfold step; fun_prop
  constructor
  · let clamp (i : ℕ) : Fin (2*A*m+1) := ⟨min i (2*A*m),(min_le_right _ _).trans_lt (Nat.lt_succ_self _)⟩
    exact (measurable_of_countable clamp).comp measurable.nat_floor
  · intro x hx
    obtain ⟨lo,hi⟩ := abs_le.mp hx
    have mm : 0 < (m : ℝ) := by exact_mod_cast hm
    have lower : 0 ≤ step x := by dsimp [step]; nlinarith [mul_nonneg (show 0 ≤ x+A by linarith) mm.le]
    have upper : step x < (2*A*m+1 : ℕ) := by
      push_cast; dsimp [step]; nlinarith [mul_le_mul_of_nonneg_right hi mm.le]
    have cap : ⌊step x⌋₊ ≤ 2*A*m := Nat.lt_succ_iff.mp ((Nat.floor_lt lower).mpr upper)
    have h₁ := Nat.floor_le lower
    have h₂ := Nat.lt_floor_add_one (step x)
    change |((min ⌊step x⌋₊ (2*A*m) : ℕ) : ℝ)/m-A-x| ≤ _
    rw [min_eq_left cap,abs_le]
    have eq : ((⌊step x⌋₊ : ℝ)/m-A-x)*m = (⌊step x⌋₊ : ℝ)-(x+A)*m := by field_simp; ring
    have half : (1/(2*(m:ℝ)))*m = 1/2 := by field_simp
    constructor
    · apply (mul_le_mul_iff_left₀ mm).mp
      rw [eq,neg_mul,half]
      dsimp only [step] at h₂; linarith
    · apply (mul_le_mul_iff_left₀ mm).mp
      rw [eq,half]; dsimp only [step] at h₁; linarith

end
end Lax641446Proofs.ScoreKeys
