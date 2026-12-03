import Lax641446.SignedRectangles
import Mathlib.Tactic

namespace Lax641446Proofs.SignedRectangles

open Lax641446.SignedRectangles Lax641446.FiniteWeights
open scoped BigOperators

variable {b : ℕ}

private theorem mono {f g : Fin b → Fin b → ℝ} (h : ∀ i j, f i j ≤ g i j) : pair f ≤ pair g :=
  Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun j _ => h i j

private theorem add (f g : Fin b → Fin b → ℝ) :
    pair (fun i j => f i j+g i j) = pair f+pair g := by
  simp only [pair,Finset.expect_add_distrib]

private theorem swap (f : Fin b → Fin b → ℝ) : pair (fun i j => f j i) = pair f :=
  Finset.expect_comm ..

/--
---
conclusion: Lax641446.SignedRectangles.factor
---
Choose a reference row and column by averaging. The rectangle test bounds the
distance to their product. Symmetry bounds disagreement of the row and column
signs at two independent indices. Fix one of those indices to obtain a common sign.
-/
theorem factor (hb : 0 < b) (v : Fin b → Fin b → Bool) (symm : ∀ i j, v i j = v j i)
    (R : ℝ) (hrect : rectError v ≤ R) :
    ∃ (c : Bool) (u : Fin b → Bool),
      (pair fun i j => disagree (v i j) (Bool.xor c (Bool.xor (u i) (u j)))) ≤ 3*R := by
  let _ : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  obtain ⟨r,_,row⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hrect
  obtain ⟨k,_,pivot⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty row
  let u (i : Fin b) := v i k
  let w (j : Fin b) := Bool.xor (v r j) (v r k)
  let e (i j : Fin b) := disagree (v i j) (Bool.xor (u i) (w j))
  let h (i : Fin b) := Bool.xor (u i) (w i)
  change pair e ≤ R at pivot
  have boolean (a b c d z : Bool) : disagree (Bool.xor a b) (Bool.xor c d) ≤
      disagree z (Bool.xor a d) + disagree z (Bool.xor c b) := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases z <;> norm_num [disagree]
  have point (i j : Fin b) : disagree (h i) (h j) ≤ e i j+e j i := by
    dsimp [h,e]; rw [← symm i j]; exact boolean ..
  have bound := mono point
  rw [add,swap e] at bound
  obtain ⟨i₀,_,ref⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty bound
  let c := h i₀
  let cost (i j : Fin b) := disagree (v i j) (Bool.xor c (Bool.xor (u i) (u j)))
  have signs (a b d z t : Bool) : disagree z (Bool.xor t (Bool.xor a b)) ≤
      disagree z (Bool.xor a d) + disagree t (Bool.xor b d) := by
    cases a <;> cases b <;> cases d <;> cases z <;> cases t <;> norm_num [disagree]
  have le := mono (f:=cost) (g:=fun i j => e i j+disagree c (h j))
    (fun i j => signs (u i) (u j) (w j) (v i j) c)
  rw [add] at le
  have col : pair (fun (_ : Fin b) j => disagree c (h j)) = 𝔼 j, disagree c (h j) :=
    Fintype.expect_const _
  rw [col] at le
  refine ⟨c,u,?_⟩
  change pair cost ≤ 3*R
  change (𝔼 j, disagree c (h j)) ≤ pair e+pair e at ref
  linarith

private theorem tensor (f : Fin b → ℝ) : pair (fun i j => f i * f j) = (𝔼 i, f i)^2 := by
  simp only [pair,← Finset.mul_expect,← Finset.expect_mul,pow_two]

/--
---
conclusion: Lax641446.SignedRectangles.incompatible
---
In the class opposite the common sign, equal row labels force a disagreement.
If the two label masses inside that class are $x,y$, their contribution is
$x^2+y^2$, at least half the square of the class mass.
-/
theorem incompatible (hb : 0 < b) (a : Fin b → Bool) (v : Fin b → Fin b → Bool)
    (symm : ∀ i j, v i j = v j i) (D R : ℝ) (hrect : rectError v ≤ R)
    (balance : ∀ s, 1/4 ≤ classMass a s) (classes : ∀ s, classError a v s ≤ D) :
    (1:ℝ)/32 ≤ D+3*R := by
  obtain ⟨c,u,close⟩ := Lax641446.SignedRectangles.factor hb v symm R hrect
  let s := !c
  let f (t : Bool) (i : Fin b) : ℝ := if a i = s ∧ u i = t then 1 else 0
  have splitAt (i : Fin b) : (if a i = s then (1:ℝ) else 0) = f false i + f true i := by
    by_cases hi : a i = s <;> cases hu : u i <;> simp [f,hi,hu]
  have total : classMass a s = (𝔼 i, f false i)+(𝔼 i, f true i) := by
    simp only [classMass,splitAt,Finset.expect_add_distrib]
  have bnd := balance s
  rw [total] at bnd
  have bd := classes s
  let fail (i j : Fin b) := disagree (v i j) (Bool.xor c (Bool.xor (u i) (u j)))
  have one (i j : Fin b) : f false i*f false j + f true i*f true j ≤
      (if a i = s ∧ a j = s then disagree (v i j) s else 0) + fail i j := by
    by_cases hi : a i = s <;> by_cases hj : a j = s <;>
      simp only [f,hi,hj,true_and,false_and,if_false,and_true,and_false,zero_mul,mul_zero,zero_add]
    all_goals cases x : u i <;> cases y : u j <;> cases z : v i j <;> cases h : c <;>
      norm_num [fail,s,x,y,z,h,disagree]
  have le := mono one
  rw [add,add,tensor,tensor] at le
  change _ ≤ classError a v s + pair fail at le
  change pair fail ≤ 3*R at close
  nlinarith only [le,bd,close,sq_nonneg ((𝔼 i, f false i)-(𝔼 i, f true i)),
    mul_nonneg (by linarith : 0 ≤ ((𝔼 i, f false i)+(𝔼 i, f true i))-1/4)
      (by linarith : 0 ≤ ((𝔼 i, f false i)+(𝔼 i, f true i))+1/4)]

end Lax641446Proofs.SignedRectangles
