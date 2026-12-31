import Lax641446.TowerOrderGrowth
import Mathlib.Tactic

namespace Lax641446Proofs.TowerOrderGrowth
open Lax641446.TowerInfinity
variable {K : Type} [Field K]

private theorem order_add_of_lt {x y : LaurentSeries K} (X : x≠0) (Y : y≠0)
    (lt : x.order<y.order) : (x+y).order=x.order := by
  have top : x.orderTop<y.orderTop := by
    rw [←HahnSeries.order_eq_orderTop_of_ne_zero X,←HahnSeries.order_eq_orderTop_of_ne_zero Y]
    exact_mod_cast lt
  have eq := HahnSeries.orderTop_add_eq_left top
  have ne : x+y≠0 := fun h => X (HahnSeries.orderTop_eq_top.mp (eq.symm.trans (by simp [h])))
  exact WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero ne).trans
    (eq.trans (HahnSeries.order_eq_orderTop_of_ne_zero X).symm))

private theorem order_inv (x : LaurentSeries K) : (x⁻¹).order = -x.order := by
  by_cases X : x=0
  · simp [X]
  have eq := HahnSeries.order_mul X (inv_ne_zero X)
  rw [mul_inv_cancel₀ X,HahnSeries.order_one] at eq
  omega

private theorem positive {x : LaurentSeries K} {r : ℕ} (large : 1<r) (h : 0<x.order) :
    (x^r+x).order=x.order := by
  have X : x≠0 := fun hx => by simp [hx] at h
  rw [add_comm]
  apply order_add_of_lt X (pow_ne_zero _ X)
  rw [HahnSeries.order_pow,nsmul_eq_mul]
  exact lt_mul_of_one_lt_left h (by exact_mod_cast large)

private theorem negative {x : LaurentSeries K} {r : ℕ} (large : 1<r) (h : x.order<0) :
    (x^r+x).order=(r:ℤ)*x.order := by
  have X : x≠0 := fun hx => by simp [hx] at h
  have lt : (x^r).order<x.order := by
    rw [HahnSeries.order_pow,nsmul_eq_mul]
    have R : (1:ℤ)<r := by exact_mod_cast large
    nlinarith
  rw [order_add_of_lt (pow_ne_zero _ X) X lt,HahnSeries.order_pow,nsmul_eq_mul]

/--
---
conclusion: Lax641446.TowerOrderGrowth.step
---
For positive order the linear term determines the sum, and for negative
order its rth power does. At order zero, multiplying the reciprocal
sum by the unit x to the power r+1 gives the original sum. The same
calculation covers a vanishing sum.
-/
theorem step (r : ℕ) (large : 1<r) (x : LaurentSeries K) :
    |x.order| ≤ |(x^r+x).order| ∧ |(rhs r x).order| ≤ r*|(x^r+x).order| := by
  have R : (1:ℤ)<r := by exact_mod_cast large
  rcases lt_trichotomy x.order 0 with neg | zero | pos
  · have right : (rhs r x).order=x.order := by
      rw [rhs,order_inv,positive large (by rw [order_inv]; omega),order_inv,neg_neg]
    rw [negative large neg,right,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    have le : |x.order|≤(r:ℤ)*|x.order| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right R.le (abs_nonneg x.order)
    exact ⟨le,le.trans (mul_le_mul_of_nonneg_left le (Int.natCast_nonneg _))⟩
  · have right : (rhs r x).order= -(x^r+x).order := by
      rw [rhs,order_inv]
      congr 1
      by_cases X : x=0
      · simp [X,show r≠0 by omega]
      have factor : ((x⁻¹)^r+x⁻¹)*x^(r+1)=x^r+x := by
        rw [pow_succ,inv_pow]
        field_simp
        ring
      by_cases Z : (x⁻¹)^r+x⁻¹=0
      · rw [Z,zero_mul] at factor
        rw [Z,←factor]
      have ord := HahnSeries.order_mul Z (pow_ne_zero (r+1) X)
      rw [factor,HahnSeries.order_pow,zero,nsmul_zero,add_zero] at ord
      exact ord.symm
    rw [zero,abs_zero,right,abs_neg]
    exact ⟨abs_nonneg _,by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right R.le (abs_nonneg (x^r+x).order)⟩
  · have right : (rhs r x).order=(r:ℤ)*x.order := by
      rw [rhs,order_inv,negative large (by rw [order_inv]; omega),order_inv]
      ring
    rw [positive large pos,right,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact ⟨le_rfl,le_rfl⟩

private theorem reach (r : ℕ) (large : 1<r) (n : ℕ) (y : Fin (n+1) → LaurentSeries K)
    (steps : ∀ j : Fin n, (y j.castSucc)^r+y j.castSucc=rhs r (y j.succ)) (i : Fin (n+1)) :
    |(rhs r (y i)).order|≤(r:ℤ)^i.rev.val*|(rhs r (y (Fin.last n))).order| := by
  let load (i : Fin (n+1)) := |(rhs r (y i)).order|
  change load i ≤ (r:ℤ)^i.rev.val*load (Fin.last n)
  induction i using Fin.reverseInduction with
  | last => simp
  | cast j ih =>
    have le := (Lax641446.TowerOrderGrowth.step r large (y j.castSucc)).2
    rw [steps] at le
    calc load j.castSucc ≤ (r:ℤ)*load j.succ := le
         _ ≤ (r:ℤ)*((r:ℤ)^j.succ.rev.val*load (Fin.last n)) :=
           mul_le_mul_of_nonneg_left ih (Int.natCast_nonneg _)
         _ = _ := by
           rw [Fin.rev_succ,Fin.rev_castSucc]
           change (r:ℤ)*((r:ℤ)^j.rev.val*load (Fin.last n))=(r:ℤ)^(j.rev.val+1)*load (Fin.last n)
           rw [pow_succ]
           ring

/--
---
conclusion: Lax641446.TowerOrderGrowth.generators
---
Iterate the right-side estimate from the oldest generator to each
later one. The order of a generator is bounded by that of its additive
sum, which equals the preceding right side.
-/
theorem generators (r : ℕ) (large : 1<r) (n : ℕ) (y : Fin (n+1) → LaurentSeries K)
    (steps : ∀ i : Fin n, (y i.castSucc)^r+y i.castSucc=rhs r (y i.succ)) :
    ∀ i : Fin n, |(y i.castSucc).order| ≤ (r:ℤ)^n*|(rhs r (y (Fin.last n))).order| := by
  intro i
  have point := (Lax641446.TowerOrderGrowth.step r large (y i.castSucc)).1
  rw [steps] at point
  refine point.trans ((reach r large n y steps i.succ).trans ?_)
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact pow_le_pow_right₀ (by exact_mod_cast large.le) (Nat.le_of_lt_succ i.succ.rev.isLt)

/--
---
conclusion: Lax641446.TowerOrderGrowth.shifted
---
Translation by a fixed residue preserves the additive sum. There are
at most n-1 steps between its preceding right side and the initial
right side of order at most re.
-/
theorem shifted [CharP K 2] (s : ℕ) (positive : 0<s) (n e : ℕ) (y : Fin (n+1) → LaurentSeries K)
    (steps : ∀ i : Fin n, (y i.castSucc)^(2^s)+y i.castSucc=rhs (2^s) (y i.succ))
    (initial : |(rhs (2^s) (y (Fin.last n))).order|≤((2^s:ℕ):ℤ)*e)
    (c : LaurentSeries K) (fixed : c^(2^s)=c) (i : Fin n) :
    |(y i.castSucc-c).order|≤((2^s:ℕ):ℤ)^n*e := by
  let r := 2^s
  have large : 1<r := one_lt_pow₀ (by decide) positive.ne'
  have : CharP (PowerSeries K) 2 := charP_of_injective_ringHom (f:=PowerSeries.C) PowerSeries.C_injective 2
  have : CharP (LaurentSeries K) 2 := IsFractionRing.charP_of_isFractionRing (PowerSeries K) 2
  have shift : (y i.castSucc-c)^r+(y i.castSucc-c)=(y i.castSucc)^r+y i.castSucc := by
    rw [show r=2^s from rfl,sub_pow_char_pow _ _ s,fixed]
    linear_combination -(CharTwo.add_self_eq_zero c)
  have point := (Lax641446.TowerOrderGrowth.step r large (y i.castSucc-c)).1
  rw [shift,steps] at point
  refine point.trans ((reach r large n y steps i.succ).trans ?_)
  calc (r:ℤ)^i.succ.rev.val*|(rhs r (y (Fin.last n))).order| ≤ (r:ℤ)^i.succ.rev.val*((r:ℤ)*e) :=
         mul_le_mul_of_nonneg_left initial (by positivity)
       _ = (r:ℤ)^(i.succ.rev.val+1)*e := by rw [pow_succ]; ring
       _ ≤ _ := by
         apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
         apply pow_le_pow_right₀ (by exact_mod_cast large.le)
         rw [Fin.rev_succ]
         exact i.rev.isLt

end Lax641446Proofs.TowerOrderGrowth
