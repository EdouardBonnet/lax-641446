import Lax641446.ProductMixing
import Lax641446Proofs.SumRectangles
import Lax641446Proofs.ConditionalTypes

namespace Lax641446Proofs.ProductMixing

open Lax641446.TagDichotomy Lax641446.FourCalibration Lax641446.SumRectangles
open Lax641446.EntropyRounding Lax641446.PrefixLaws Lax641446.SignedRectangles
open Lax641446Proofs.PrefixLaws Lax641446Proofs.FourCalibration Lax641446Proofs.SumRectangles
open scoped BigOperators Classical
noncomputable section

def variance {q : ℕ} (f : Fin q → ℝ) := (𝔼 a, (f a)^2)-(𝔼 a, f a)^2

def covariance {q : ℕ} (D : Four q) (i j : Fin 4) (f g : Fin q → ℝ) :=
  mean D.law (fun e => f (D.query e i)*g (D.query e j)) - (𝔼 a, f a)*(𝔼 a, g a)

theorem parallelogram {q : ℕ} (f g : Fin q → ℝ) :
    variance (f+g)+variance (f-g)=2*(variance f+variance g) := by
  simp only [variance,Pi.add_apply,Pi.sub_apply,pow_two,add_mul,mul_add,sub_mul,mul_sub,
    Finset.expect_add_distrib,Finset.expect_sub_distrib]
  ring

theorem bilinear {q : ℕ} (D : Four q) (μ : ℝ) (mix : Mixing D μ)
    (symmetry : Lax641446.ProductMixing.Exchangeable D) (i j : Fin 4) (ne : i ≠ j) (f g : Fin q → ℝ) :
    |covariance D i j f g| ≤ (μ/2)*(variance f+variance g) := by
  have sym := symmetry (Equiv.swap i j) (fun a => g (a i)*f (a j))
  simp only [Equiv.swap_apply_left,Equiv.swap_apply_right] at sym
  have swap : mean D.law (fun e => f (D.query e i)*g (D.query e j)) =
      mean D.law (fun e => g (D.query e i)*f (D.query e j)) := by
    exact (congrArg (mean D.law) (funext fun e => mul_comm (f (D.query e i)) (g (D.query e j)))).trans sym
  have pol : covariance D i j (f+g) (f+g)-covariance D i j (f-g) (f-g)=4*covariance D i j f g := by
    simp only [covariance,Pi.add_apply,Pi.sub_apply,add_mul,mul_add,sub_mul,mul_sub,
      mean_add,mean_sub,Finset.expect_add_distrib,Finset.expect_sub_distrib]
    rw [swap]; ring
  have diag (h : Fin q → ℝ) : |covariance D i j h h| ≤ μ*variance h := by
    simpa only [variance,covariance,pow_two] using mix.pairs i j ne h
  have plus := abs_le.mp (diag (f+g))
  have minus := abs_le.mp (diag (f-g))
  have v := congrArg (fun a => μ*a) (parallelogram f g)
  apply abs_le.mpr
  constructor <;> linarith only [pol,v,plus.1,plus.2,minus.1,minus.2]

theorem cross_mean {q : ℕ} (D : Four q) (f : (Fin 4 → Fin (q*q)) → ℝ) :
    mean (cross D).law (fun e => f ((cross D).query e)) =
    mean D.law (fun e => mean D.law (fun d => f (fun i => finProdFinEquiv (D.query e i,D.query d i)))) := by
  have id := mean_map (joint D.law D.law) (finProdFinEquiv (m:=D.seeds) (n:=D.seeds))
    (fun e => f (fun i => finProdFinEquiv (D.query (finProdFinEquiv.symm e).1 i,D.query (finProdFinEquiv.symm e).2 i)))
  rw [mean_joint] at id
  simp only [Equiv.symm_apply_apply] at id
  exact id

/--
---
conclusion: Lax641446.ProductMixing.independent
---
For each first pair of questions apply the polarized mixing estimate to the
two slices of the test function. Apply the original estimate to their means.
The sum of the mean conditional variance and the variance of those means is
the variance of the function under the uniform product law.
-/
theorem independent {q : ℕ} (D : Four q) (μ : ℝ) (mix : Mixing D μ)
    (symmetry : Lax641446.ProductMixing.Exchangeable D) : Mixing (cross D) μ := by
  refine ⟨mix.nonnegative,?_,?_⟩
  · intro i f
    rw [cross_mean D (fun a => f (a i)),uniform_cross]
    let row (a d : Fin q) := f (finProdFinEquiv (a,d))
    change mean D.law (fun e => mean D.law (fun d => row (D.query e i) (D.query d i))) = _
    have inner (e) := mix.uniform i (row (D.query e i))
    simp_rw [inner]
    exact mix.uniform i (fun a => 𝔼 d, row a d)
  · intro i j ne f
    let row (a d : Fin q) := f (finProdFinEquiv (a,d))
    let avg (a : Fin q) := 𝔼 d, row a d
    let v (a : Fin q) := variance (row a)
    have first : (𝔼 a, f a) = 𝔼 a, avg a := uniform_cross f
    have second := uniform_cross (fun a => (f a)^2)
    have decomp : (𝔼 a, v a)+variance avg=variance f := by
      simp only [v,variance,Finset.expect_sub_distrib,first,second,pair,avg,row]; ring
    let err (e : Fin D.seeds) := covariance D i j (row (D.query e i)) (row (D.query e j))
    have localBound (e) : |err e| ≤ (μ/2)*(v (D.query e i)+v (D.query e j)) :=
      bilinear D μ mix symmetry i j ne _ _
    have raw := (Lax641446Proofs.ConditionalTypes.abs_mean D.law err).trans (mean_mono D.law localBound)
    rw [mean_scale,mean_add,mix.uniform,mix.uniform] at raw
    have other := mix.pairs i j ne avg
    have total : mean (cross D).law (fun e => f ((cross D).query e i)*f ((cross D).query e j))-(𝔼 a, f a)^2 =
        mean D.law err + covariance D i j avg avg := by
      rw [cross_mean D (fun a => f (a i)*f (a j)),first]
      simp only [err,covariance,mean_sub,avg,row,pow_two]; ring
    rw [total]
    have od : |covariance D i j avg avg| ≤ μ*variance avg := by simpa only [variance,covariance,pow_two] using other
    apply (abs_add_le _ _).trans
    change _ ≤ μ*variance f
    rw [← decomp]
    linarith only [raw,od]

end
end Lax641446Proofs.ProductMixing
