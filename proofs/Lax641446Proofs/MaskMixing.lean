import Lax641446.MaskMixing
import Mathlib.Tactic

namespace Lax641446Proofs.MaskMixing

open Lax641446.MaskMixing
open scoped Classical
variable {K : Type} [Field K]

/--
---
conclusion: Lax641446.MaskMixing.weight_ratio
---
Cancel the common factor from the two Lagrange weights. The remaining sign is 1 in characteristic 2.
-/
theorem weight_ratio [CharP K 2] {a b c d : K} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    lagrangeWeight a b c d / lagrangeWeight b a c d = maskRatio a b c d := by
  have sign : b-a = a-b := by rw [← neg_sub,CharTwo.neg_eq]
  simp only [lagrangeWeight,maskRatio,div_eq_mul_inv,inv_inv,sign]
  field_simp [sub_ne_zero.mpr hab,sub_ne_zero.mpr hac,sub_ne_zero.mpr had]

/--
---
conclusion: Lax641446.MaskMixing.ratio_bijection
---
Write the fractional-linear ratio as $k+L/(a-d)$ with $L=k(b-a)$. Away from the pole,
its inverse is $a-L/(t-k)$. The two other forbidden arguments yield 0 and $k^2$.
-/
theorem ratio_bijection {a b c : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let k := (b-c)/(a-c)
    k ≠ 0 ∧ k ≠ k^2 ∧ Set.BijOn (maskRatio a b c) {d | d ≠ a ∧ d ≠ b ∧ d ≠ c}
      {t | t ≠ 0 ∧ t ≠ k ∧ t ≠ k^2} := by
  let k := (b-c)/(a-c)
  let L := k*(b-a)
  have hk : k ≠ 0 := div_ne_zero (sub_ne_zero.mpr hbc) (sub_ne_zero.mpr hac)
  have hk1 : k ≠ 1 := by
    intro he
    have eq := (div_eq_iff (sub_ne_zero.mpr hac)).mp he
    apply hab
    linear_combination -eq
  have hk2 : k ≠ k^2 := by
    intro he
    have z : k*(k-1) = 0 := by linear_combination -he
    exact hk1 (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hk))
  have hL : L ≠ 0 := mul_ne_zero hk (sub_ne_zero.mpr hab.symm)
  let φ (d : K) := k+L/(a-d)
  let ψ (t : K) := a-L/(t-k)
  have formula (d : K) (hd : d ≠ a) : maskRatio a b c d = φ d := by
    change k*((b-d)/(a-d)) = k+k*(b-a)/(a-d)
    field_simp [sub_ne_zero.mpr hd.symm]
    ring
  have away (d : K) (hd : d ≠ a) : φ d ≠ k := by
    change k+L/(a-d) ≠ k
    exact fun eq => div_ne_zero hL (sub_ne_zero.mpr hd.symm) ((add_right_inj k).mp (by simpa using eq))
  have back (d : K) (hd : d ≠ a) : ψ (φ d) = d := by
    dsimp [ψ,φ]
    field_simp [hL,sub_ne_zero.mpr hd.symm]
    ring
  have pole (t : K) (ht : t ≠ k) : ψ t ≠ a := by
    exact fun eq => div_ne_zero hL (sub_ne_zero.mpr ht) (sub_eq_self.mp eq)
  have forth (t : K) (ht : t ≠ k) : φ (ψ t) = t := by
    dsimp [ψ,φ]
    field_simp [hL,sub_ne_zero.mpr ht]
    ring
  have atb : φ b = 0 := by rw [← formula _ hab.symm]; simp [maskRatio]
  have atc : φ c = k^2 := by rw [← formula _ hac.symm]; simp [maskRatio,k,pow_two]
  refine ⟨hk,hk2,?_,?_,?_⟩
  · rintro d ⟨da,db,dc⟩
    change maskRatio a b c d ≠ 0 ∧ _ ∧ _
    rw [formula _ da]
    exact ⟨fun eq => db ((back _ da).symm.trans ((congrArg ψ (eq.trans atb.symm)).trans (back _ hab.symm))),
      away _ da, fun eq => dc ((back _ da).symm.trans ((congrArg ψ (eq.trans atc.symm)).trans (back _ hac.symm)))⟩
  · rintro d ⟨da,_,_⟩ e ⟨ea,_,_⟩ eq
    rw [formula _ da,formula _ ea] at eq
    exact (back _ da).symm.trans ((congrArg ψ eq).trans (back _ ea))
  · rintro t ⟨tz,tk,tc⟩
    refine ⟨ψ t,⟨pole _ tk,?_,?_⟩,(formula _ (pole _ tk)).trans (forth _ tk)⟩
    · intro eq
      exact tz ((forth _ tk).symm.trans ((congrArg φ eq).trans atb))
    · intro eq
      exact tc ((forth _ tk).symm.trans ((congrArg φ eq).trans atc))

/--
---
conclusion: Lax641446.MaskMixing.squared_norm
---
The full group average vanishes at every starting mask. The remaining sum is the negative
of two translations. Each translation preserves the sum of squares.
-/
theorem squared_norm {A : Type} [Group A] [Fintype A] (u v : A) (huv : u ≠ v)
    (g : A → ℝ) (centered : ∑ m, g m = 0) :
    ∑ m, maskAverage u v g m ^ 2 ≤ (2 / ((Fintype.card A : ℝ)-2))^2 * ∑ m, g m ^ 2 := by
  let N : ℝ := (Fintype.card A : ℝ)-2
  have numerator (m : A) : ∑ t ∈ (Finset.univ.erase u).erase v, g (m*t) = -(g (m*u)+g (m*v)) := by
    have all : ∑ t : A, g (m*t) = 0 := (Equiv.sum_comp (Equiv.mulLeft m) g).trans centered
    have first := Finset.sum_erase_add (Finset.univ : Finset A) (fun t => g (m*t)) (Finset.mem_univ u)
    have second := Finset.sum_erase_add (Finset.univ.erase u) (fun t => g (m*t))
      (Finset.mem_erase.mpr ⟨huv.symm,Finset.mem_univ v⟩)
    linarith
  have point (m : A) : (g (m*u)+g (m*v))^2 ≤ 2*(g (m*u)^2+g (m*v)^2) := by
    nlinarith only [sq_nonneg (g (m*u)-g (m*v))]
  have perm (t : A) : ∑ m, g (m*t)^2 = ∑ m, g m^2 :=
    Equiv.sum_comp (Equiv.mulRight t) (fun x : A => g x^2)
  simp only [maskAverage,numerator,div_pow,even_two.neg_pow,← Finset.sum_div]
  calc
    _ ≤ (∑ m : A, 2*(g (m*u)^2+g (m*v)^2)) / N^2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => point m) (sq_nonneg N)
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,perm,perm]
      dsimp [N]
      ring

end Lax641446Proofs.MaskMixing
