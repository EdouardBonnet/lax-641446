import Lax641446.CayleySpectrum
import Lax641446Proofs.PrefixLaws
import Mathlib.Tactic

namespace Lax641446Proofs.CayleySpectrum
open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.CayleySpectrum Lax641446.MaskedWalk
open Lax641446Proofs.PrefixLaws
open scoped BigOperators Classical
noncomputable section

theorem sign_add (a b : ZMod 2) : sign (a+b)=sign a*sign b := by
  have cases2 : ∀ x : ZMod 2, x=0 ∨ x=1 := by decide
  have one : (1:ZMod 2)+1=0 := by decide
  rcases cases2 a with rfl|rfl <;> rcases cases2 b with rfl|rfl <;>
    simp only [zero_add,add_zero,one,sign,ite_true,one_ne_zero,ite_false] <;> norm_num

theorem sign_sub (a b : ZMod 2) : sign (a-b)=sign a*sign b := by
  have twice : ∀ b : ZMod 2, -b=b := by decide
  rw [sub_eq_add_neg,twice,sign_add]

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Fintype V] [Module K V]
local instance : Fintype (Module.Dual K V) := Fintype.ofInjective (fun L : Module.Dual K V => (L : V → K)) DFunLike.coe_injective

theorem dual_card : Fintype.card (Module.Dual K V)=Fintype.card V := by
  rw [Module.card_eq_pow_finrank (K:=K),Subspace.dual_finrank_eq,← Module.card_eq_pow_finrank]

theorem orthogonal (ℓ : K →+ ZMod 2) (onto : ∃ a, ℓ a ≠ 0) (x : V) :
    (∑ L : Module.Dual K V, character ℓ L x) = if x=0 then (Fintype.card V:ℝ) else 0 := by
  by_cases zero : x=0
  · simp [zero,character,sign,dual_card]
  · obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K zero
    obtain ⟨a,ha⟩ := onto
    let shift := a • l
    have minus (L : Module.Dual K V) : character ℓ (L+shift) x= -(character ℓ L x) := by
      have value : shift x=a := by simp [shift,hl]
      simp only [character,LinearMap.add_apply,value,map_add,sign_add,show sign (ℓ a) = -1 from if_neg ha,mul_neg_one]
    have swap := Equiv.sum_comp (Equiv.addRight shift) (fun L : Module.Dual K V => character ℓ L x)
    change ∑ L : Module.Dual K V, character ℓ (L+shift) x = _ at swap
    simp only [minus,Finset.sum_neg_distrib] at swap
    rw [if_neg zero]; linarith

def coeff (ℓ : K →+ ZMod 2) (f : V → ℝ) (L : Module.Dual K V) := 𝔼 x, (f x*character ℓ L x)

omit [Fintype K] in
theorem coeff_zero (ℓ : K →+ ZMod 2) (f : V → ℝ) : coeff ℓ f 0=𝔼 x, f x := by
  simp [coeff,character,sign]

theorem inversion (ℓ : K →+ ZMod 2) (onto : ∃ a, ℓ a ≠ 0) (f : V → ℝ) (x : V) :
    ∑ L, coeff ℓ f L*character ℓ L x = f x := by
  have ch (L : Module.Dual K V) (y : V) : character ℓ L (y-x)=character ℓ L y*character ℓ L x := by
    simp only [character,map_sub,sign_sub]
  calc
    _ = 𝔼 y, ∑ L : Module.Dual K V, f y*character ℓ L (y-x) := by
      simp only [Finset.expect_sum_comm,coeff,Finset.expect_mul,ch,mul_assoc]
    _ = 𝔼 y, (if y=x then f y*(Fintype.card V:ℝ) else 0) := by
      simp_rw [← Finset.mul_sum,orthogonal ℓ onto,sub_eq_zero]
      apply Finset.expect_congr rfl; intro y _; by_cases eq : y=x <;> simp [eq]
    _ = f x := by
      rw [Fintype.expect_eq_sum_div_card]
      simp [Fintype.card_ne_zero]

theorem spectral_sum (ℓ : K →+ ZMod 2) (onto : ∃ a, ℓ a ≠ 0) (D : Law V) (f g : V → ℝ) :
    (𝔼 x, mean D (fun h => f x*g (x+h))) =
      ∑ L, (coeff ℓ f L*coeff ℓ g L)*mean D (character ℓ L) := by
  have point (x h : V) : f x*g (x+h)=
      ∑ L : Module.Dual K V, ((coeff ℓ g L)*(f x*character ℓ L x))*character ℓ L h := by
    rw [← inversion ℓ onto g (x+h),Finset.mul_sum]
    apply Finset.sum_congr rfl; intro L _
    simp only [character,map_add,sign_add]; ring
  have distribute (x : V) :
      mean D (fun h => ∑ L : Module.Dual K V, (coeff ℓ g L*(f x*character ℓ L x))*character ℓ L h) =
      ∑ L : Module.Dual K V, (coeff ℓ g L*(f x*character ℓ L x))*mean D (character ℓ L) := by
    simp only [mean,Finset.mul_sum]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro L _
    exact Finset.sum_congr rfl (fun h _ => by ring)
  simp only [point,distribute,Finset.expect_sum_comm,← Finset.expect_mul,← Finset.mul_expect]
  apply Finset.sum_congr rfl; intro L _; dsimp [coeff]; ring

theorem parseval (ℓ : K →+ ZMod 2) (onto : ∃ a, ℓ a ≠ 0) (f : V → ℝ) :
    (𝔼 x, (f x)^2)=∑ L : Module.Dual K V, (coeff ℓ f L)^2 := by
  have kernel (L : Module.Dual K V) : character ℓ L (0:V)=1 := by simp [character,sign]
  have h := spectral_sum ℓ onto (Lax641446.PrefixLaws.certain (0:V)) f f
  have point (g : V → ℝ) : mean (Lax641446.PrefixLaws.certain (0:V)) g=g 0 := by simp [mean,Lax641446.PrefixLaws.certain]
  simpa only [point,add_zero,kernel,mul_one,pow_two] using h

/--
---
conclusion: Lax641446.CayleySpectrum.covariance
---
Expand the second observable in the additive characters indexed by field-linear
functionals. The zero functional contributes the product of the means. Every
remaining term is bounded by its eigenvalue bound times half the sum of the two
squared Fourier coefficients. Parseval sums these squares to the variances.
-/
theorem covariance (D : Law V) (ℓ : K →+ ZMod 2) (onto : ∃ a, ℓ a ≠ 0) (μ : ℝ) (hμ : 0 ≤ μ)
    (bounds : ∀ L : Module.Dual K V, L ≠ 0 → |mean D (character ℓ L)| ≤ μ) (f g : V → ℝ) :
    |(𝔼 x, mean D (fun h => f x*g (x+h)))-(𝔼 x, f x)*(𝔼 x, g x)| ≤
      (μ/2)*(variance f+variance g) := by
  let S := Finset.univ.erase (0 : Module.Dual K V)
  let term (L : Module.Dual K V) := (coeff ℓ f L*coeff ℓ g L)*mean D (character ℓ L)
  have eigZero : mean D (character ℓ (0 : Module.Dual K V))=1 := by
    change mean D (fun x => sign (ℓ ((0 : Module.Dual K V) x)))=1
    simp only [LinearMap.zero_apply,map_zero,sign,ite_true,mean_const]
  have removed := Finset.sum_erase_add Finset.univ term (Finset.mem_univ 0)
  have split : (𝔼 x, mean D (fun h => f x*g (x+h)))-(𝔼 x, f x)*(𝔼 x, g x) = ∑ L ∈ S, term L := by
    rw [spectral_sum ℓ onto]; change (∑ L, term L)-_=_
    rw [← removed]; dsimp only [term]; rw [coeff_zero,coeff_zero,eigZero,mul_one]; ring
  have square (v : V → ℝ) : ∑ L ∈ S, (coeff ℓ v L)^2 = variance v := by
    have h := Finset.sum_erase_add Finset.univ (fun L => (coeff ℓ v L)^2) (Finset.mem_univ 0)
    rw [coeff_zero,← parseval ℓ onto] at h
    dsimp [S,variance]; linarith
  have each (L) (mem : L ∈ S) :
      |term L| ≤ (μ/2)*((coeff ℓ f L)^2+(coeff ℓ g L)^2) := by
    have h := bounds L (Finset.mem_erase.mp mem).1
    unfold term; rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans
    have amp : |coeff ℓ f L*coeff ℓ g L| ≤ ((coeff ℓ f L)^2+(coeff ℓ g L)^2)/2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|coeff ℓ f L|-|coeff ℓ g L|),sq_abs (coeff ℓ f L),sq_abs (coeff ℓ g L)]
    exact (mul_le_mul_of_nonneg_right amp hμ).trans_eq (by ring)
  rw [split]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h := Finset.sum_le_sum each
  simpa only [← Finset.mul_sum,Finset.sum_add_distrib,square] using h

end
end Lax641446Proofs.CayleySpectrum
