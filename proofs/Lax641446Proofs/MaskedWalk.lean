import Lax641446.MaskedWalk
import Lax641446Proofs.MaskedParity
import Lax641446Proofs.MaskSpectrum

namespace Lax641446Proofs.MaskedWalk
open Lax641446.MaskedParity Lax641446.MaskedParity.Presentation Lax641446.MaskedWalk
open Lax641446.MaskSpectrum Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.FourCalibration
open Lax641446Proofs.PrefixLaws Lax641446Proofs.MaskedParity Lax641446Proofs.MaskSpectrum
open Lax641446Proofs.FourCalibration
open scoped Classical BigOperators
noncomputable section

theorem expect_product {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 x, f x) = 𝔼 m, 𝔼 a, f (a,m) := by
  calc
    _ = 𝔼 a, 𝔼 m, f (a,m) := by simpa only [Finset.univ_product_univ] using Finset.expect_product Finset.univ Finset.univ f
    _ = _ := Finset.expect_comm ..

theorem translated_pair {b : ℕ} (P : Presentation b)
    (f : Fin b → ℝ) (t : Times P.K) (h : P.space) :
    (𝔼 x, (f (P.position t h 2 x)*f (P.position t h 1 x))) =
    𝔼 x : P.space × P.Kˣ, (f (P.label x)*f (P.label (x.1+(t 1-t 2) • h,x.2*multiplier t))) := by
  let shift := (Equiv.addRight (t 2 • h)).prodCongr (Equiv.mulRight (weight t 2))
  apply Fintype.expect_equiv shift
  intro x
  change f (P.label (x.1+t 2 • h,x.2*weight t 2))*f (P.label (x.1+t 1 • h,x.2*weight t 1)) =
      f (P.label (x.1+t 2 • h,x.2*weight t 2))*f (P.label (x.1+t 2 • h+(t 1-t 2) • h,x.2*weight t 2*multiplier t))
  rw [sub_smul]
  have spaceEq : x.1+t 2 • h+(t 1 • h-t 2 • h)=x.1+t 1 • h := by abel
  have maskEq : x.2*weight t 2*multiplier t=x.2*weight t 1 := by
    unfold multiplier
    calc
      _ = x.2*((weight t 1/weight t 2)*weight t 2) := by ac_rfl
      _ = _ := by simp
  rw [spaceEq,maskEq]

theorem pair_average {b : ℕ} (P : Presentation b) (μ : ℝ) (bounds : Bounds P μ) (f : Fin b → ℝ) :
    mean P.four.law (fun e => f (P.four.query e 2)*f (P.four.query e 1)) =
    𝔼 t : Times P.K, 𝔼 m : P.Kˣ, spatial P (fun x => f (P.label (x,m)))
      (fun x => f (P.label (x,m*multiplier t))) := by
  rw [average P (fun a => f (a 2)*f (a 1))]
  apply Finset.expect_congr rfl; intro t _
  let a := Units.mk0 (t 1-t 2) (sub_ne_zero.mpr (t.injective.ne (by decide)))
  let d (x : P.space × P.Kˣ) (h : P.space) := f (P.label x)*f (P.label (x.1+h,x.2*multiplier t))
  have shift (h) := translated_pair P f t h
  simp_rw [shift]
  let Q := uniform (P.space × P.Kˣ) inferInstance
  have E (g : P.space × P.Kˣ → ℝ) : (𝔼 x, g x)=mean Q g := (mean_uniform _ _).symm
  change mean P.directions (fun h => 𝔼 x, d x ((a:P.K) • h))=_
  simp_rw [E]
  rw [mean_swap]
  simp_rw [bounds.scalar a]
  rw [← E,expect_product]
  rfl

theorem mean_abs_eq {A : Type} [Fintype A] (inh : Nonempty A) (f : A → ℝ) :
    |𝔼 a, f a| ≤ 𝔼 a, |f a| := by
  simpa only [mean_uniform] using Lax641446Proofs.ConditionalTypes.abs_mean (uniform A inh) f

theorem var_center {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) :
    (𝔼 a, (f a-(𝔼 x, f x))^2)=variance f := by
  let c := 𝔼 a, f a
  have sq (a) : (f a-c)^2=(f a)^2-2*c*f a+c^2 := by ring
  change (𝔼 a, (f a-c)^2)=_
  simp only [sq,Finset.expect_add_distrib,Finset.expect_sub_distrib,← Finset.mul_expect,Fintype.expect_const,variance,c]
  ring

theorem variance_nonneg {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) : 0 ≤ variance f := by
  rw [← var_center]; exact Finset.expect_nonneg fun _ _ => sq_nonneg _

theorem maskCov {b : ℕ} (P : Presentation b) (μ : ℝ) (bounds : Bounds P μ) (g : P.Kˣ → ℝ) :
    |(𝔼 t : Times P.K, correlation g (multiplier t))-(𝔼 m, g m)^2| ≤ μ*variance g := by
  let := P.fourTimes
  let c := 𝔼 m, g m
  let h := fun m => g m-c
  have center : (𝔼 m, h m)=0 := by simp [h,c,Finset.expect_sub_distrib]
  have corr (r : P.Kˣ) : correlation h r=correlation g r-c^2 := by
    have pt (m) : h m*h (m*r)=g m*g (m*r)-c*g (m*r)-c*g m+c^2 := by dsimp [h]; ring
    simp only [correlation,pt,Finset.expect_add_distrib,Finset.expect_sub_distrib,
      ← Finset.mul_expect,Fintype.expect_const,mean_translate g r,c]; ring
  have eq := Lax641446.MaskSpectrum.masked P.fourTimes h center
  simp only [corr,Finset.expect_sub_distrib,Fintype.expect_const] at eq
  rw [show (𝔼 m, (h m)^2)=variance g from var_center g] at eq
  exact eq.trans (mul_le_mul_of_nonneg_right bounds.mask (variance_nonneg g))

theorem base_pair {b : ℕ} (P : Presentation b) (μ : ℝ) (bounds : Bounds P μ) (f : Fin b → ℝ) :
    |mean P.four.law (fun e => f (P.four.query e 2)*f (P.four.query e 1))-(𝔼 i, f i)^2| ≤ μ*variance f := by
  let := P.fourTimes
  let slice (m : P.Kˣ) (x : P.space) := f (P.label (x,m))
  let g (m : P.Kˣ) := 𝔼 x, slice m x
  let v (m : P.Kˣ) := variance (slice m)
  let err (t : Times P.K) (m : P.Kˣ) := spatial P (slice m) (slice (m*multiplier t))-g m*g (m*multiplier t)
  have atMask (t : Times P.K) (m) : |err t m| ≤ (μ/2)*(v m+v (m*multiplier t)) := bounds.space _ _
  have inner (t : Times P.K) : |𝔼 m, err t m| ≤ μ*(𝔼 m, v m) := by
    have est := (mean_abs_eq inferInstance (err t)).trans (Finset.expect_le_expect (s:=Finset.univ) (fun m _ => atMask t m))
    simp only [← Finset.mul_expect,Finset.expect_add_distrib,mean_translate v] at est
    linarith only [est]
  have outer := (mean_abs_eq P.fourTimes (fun t => 𝔼 m, err t m)).trans
    (Finset.expect_le_expect (s:=Finset.univ) (fun t _ => inner t))
  simp only [Fintype.expect_const] at outer
  have numbers (h : Fin b → ℝ) : (𝔼 i, h i)=𝔼 m, 𝔼 x, h (P.label (x,m)) :=
    (Fintype.expect_equiv P.label (fun x => h (P.label x)) h (fun _ => rfl)).symm.trans (expect_product _)
  have decomp : (𝔼 m, v m)+variance g=variance f := by
    simp only [v,variance,slice,g,Finset.expect_sub_distrib,numbers f,numbers (fun i => (f i)^2)]
    ring
  have split : mean P.four.law (fun e => f (P.four.query e 2)*f (P.four.query e 1))-(𝔼 i, f i)^2 =
      (𝔼 t, 𝔼 m, err t m) + ((𝔼 t, correlation g (multiplier t))-(𝔼 m, g m)^2) := by
    rw [pair_average P μ bounds f,numbers f]
    simp only [err,Finset.expect_sub_distrib,correlation,g,slice]; ring
  rw [split,← decomp]; apply (abs_add_le _ _).trans
  linarith only [outer,maskCov P μ bounds g]

/--
---
conclusion: Lax641446.MaskedWalk.pairs
---
Recenter the uniform origin and mask at one endpoint. The remaining displacement
has the original direction law even after conditioning on the field times. Apply
the spatial estimate to the slices at the two masks and the missing-multiplier bound
to their spatial averages. The two variances sum to the full variance.
-/
theorem pairs {b : ℕ} (P : Presentation b) (μ : ℝ) (bounds : Bounds P μ) : Mixing P.four μ := by
  refine ⟨bounds.nonnegative,P.marginals,?_⟩
  intro i j ne f
  have permutations : ∀ i j : Fin 4, i ≠ j → ∃ p : Equiv.Perm (Fin 4), p 2=i ∧ p 1=j := by decide
  obtain ⟨p,hi,hj⟩ := permutations i j ne
  have eq := P.exchangeable p (fun a => f (a 2)*f (a 1))
  simp only [hi,hj] at eq
  rw [eq]; exact base_pair P μ bounds f

end
end Lax641446Proofs.MaskedWalk
