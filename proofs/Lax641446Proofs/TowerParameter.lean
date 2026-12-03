import Lax641446.TowerParameter
import Mathlib.Tactic

namespace Lax641446Proofs.TowerParameter
open Lax641446.TowerIntegral Lax641446.TowerNormPolynomial Lax641446.TowerParameter Polynomial
open scoped Classical
noncomputable section
variable (K : Type) [Field K]

private theorem on_polynomial (p : Polynomial K) :
    reciprocal K (algebraMap (Polynomial K) (RatFunc K) p)=aeval (RatFunc.X⁻¹ : RatFunc K) p := by
  unfold reciprocal
  exact IsFractionRing.lift_algebraMap _ p

private theorem on_x : reciprocal K RatFunc.X=(RatFunc.X : RatFunc K)⁻¹ := by
  rw [←RatFunc.algebraMap_X,on_polynomial,aeval_X,RatFunc.algebraMap_X]

private theorem on_c (c : K) : reciprocal K (algebraMap K (RatFunc K) c)=algebraMap K (RatFunc K) c := by
  change reciprocal K (algebraMap (Polynomial K) (RatFunc K) (C c))=_
  rw [on_polynomial,aeval_C]

private theorem polynomial_map (g : RatFunc K →+* RatFunc K) (fixed : ∀ c : K, g (algebraMap K (RatFunc K) c)=algebraMap K (RatFunc K) c)
    (p : Polynomial K) (v : RatFunc K) : g (aeval v p)=aeval (g v) p := by
  change g (p.eval₂ _ v)=p.eval₂ _ _
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fixed

/--
---
conclusion: Lax641446.TowerParameter.inversion
---
The reciprocal substitution fixes each constant and sends the
indeterminate to its inverse. Applying it twice is the identity on
all polynomials and hence on each fraction of two polynomials.
-/
theorem inversion : Function.Involutive (reciprocal K) := by
  have poly (p : Polynomial K) : reciprocal K (reciprocal K (algebraMap (Polynomial K) (RatFunc K) p))=algebraMap _ _ p := by
    rw [on_polynomial,polynomial_map K _ (on_c K),map_inv₀,on_x,inv_inv]
    exact RatFunc.aeval_X_left_eq_algebraMap p
  intro f
  conv_lhs => rw [←f.num_div_denom,map_div₀,map_div₀,poly,poly,f.num_div_denom]

/--
---
conclusion: Lax641446.TowerParameter.expansions
---
At a finite point Taylor expansion sends the geometric variable to
the point plus the uniformizer. At infinity the geometric variable
becomes the inverse uniformizer. Expressing the rational function as
its reduced numerator divided by its denominator gives the stated
evaluation over the Laurent series field.
-/
theorem expansions (a : K) (f : RatFunc K) :
    chart K a RatFunc.X⁻¹ = incl K (PowerSeries.C a + PowerSeries.X) ∧
    (∀ c : K, chart K a (algebraMap K (RatFunc K) c)=incl K (PowerSeries.C c)) ∧
    atInfinity K f=Lax641446.TowerNormControl.infinityValue (reciprocal K f) := by
  have finpoly (p : Polynomial K) : finitePoint a (algebraMap (Polynomial K) (RatFunc K) p)=incl K (translate a p) := by
    unfold finitePoint; exact IsFractionRing.lift_algebraMap _ p
  constructor
  · simp only [chart,RingHom.comp_apply,map_inv₀,on_x,inv_inv]
    rw [←RatFunc.algebraMap_X,finpoly]
    congr 1
    change (((taylor a X:Polynomial K):PowerSeries K))=_
    rw [taylor_X]; simp [add_comm]
  constructor
  · intro c
    simp only [chart,RingHom.comp_apply,on_c]
    change finitePoint a (algebraMap (Polynomial K) (RatFunc K) (C c))=_
    rw [finpoly]
    change incl K (((taylor a (C c) : Polynomial K):PowerSeries K))=_
    rw [taylor_C,Polynomial.coe_C]
  · let g := reciprocal K f
    have double : reciprocal K g=f := Lax641446.TowerParameter.inversion K f
    have iv : atInfinity K RatFunc.X=incl K PowerSeries.X :=
      (RatFunc.coe_X (F:=K)).trans (PowerSeries.coe_X (R:=K)).symm
    have constants (c : K) : atInfinity K (algebraMap K (RatFunc K) c)=incl K (PowerSeries.C c) := by
      change ((RatFunc.C c : RatFunc K):LaurentSeries K)=_
      rw [←RatFunc.algebraMap_C]
      exact (RatFunc.coe_coe (C c)).symm.trans (congrArg (incl K) (Polynomial.coe_C c))
    have eval (p : Polynomial K) : atInfinity K (aeval (RatFunc.X⁻¹ : RatFunc K) p)=
        p.eval₂ ((incl K).comp PowerSeries.C) (incl K PowerSeries.X)⁻¹ := by
      change atInfinity K (p.eval₂ _ _)=_
      rw [Polynomial.hom_eval₂,map_inv₀,iv]
      congr 1
      exact RingHom.ext constants
    change atInfinity K f=Lax641446.TowerNormControl.infinityValue g
    calc atInfinity K f = atInfinity K (reciprocal K (algebraMap _ _ g.num/algebraMap _ _ g.denom)) := by rw [g.num_div_denom,double]
         _ = _ := by rw [map_div₀,map_div₀,on_polynomial,on_polynomial,eval,eval]; rfl

end
end Lax641446Proofs.TowerParameter
