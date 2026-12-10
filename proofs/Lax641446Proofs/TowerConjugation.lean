import Lax641446.TowerConjugation
import Mathlib.Tactic

namespace Lax641446Proofs.TowerConjugation
open Module Polynomial Lax641446.TowerLocalBasis Lax641446.TowerIntegral Lax641446.TowerField
open Lax641446.TowerConjugation Lax641446.TowerParameter
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K]

/--
---
conclusion: Lax641446.TowerConjugation.basic
---
The two maps extend coefficientwise substitution on polynomials and
power series to their fraction fields. The polynomial variable is fixed.
-/
theorem basic (σ : K ≃+* K) :
    rational σ RatFunc.X=RatFunc.X ∧
    (∀ c : K,rational σ (algebraMap K (RatFunc K) c)=algebraMap K (RatFunc K) (σ c)) ∧
    ∀ p : PowerSeries K,laurent σ (incl K p)=incl K (PowerSeries.map σ.toRingHom p) := by
  have poly (p : Polynomial K) :
      rational σ (algebraMap (Polynomial K) (RatFunc K) p)=algebraMap _ _ (p.map σ.toRingHom) :=
    IsFractionRing.lift_algebraMap _ p
  refine ⟨?_,?_,fun p => IsFractionRing.lift_algebraMap _ p⟩
  · rw [←RatFunc.algebraMap_X,poly,Polynomial.map_X]
  · intro c
    change rational σ (algebraMap (Polynomial K) (RatFunc K) (C c))=algebraMap _ _ (C (σ c))
    rw [poly,Polynomial.map_C]; rfl

/--
---
conclusion: Lax641446.TowerConjugation.charts
---
On constants both composites act by the given automorphism. On the
geometric parameter both yield the transformed base value plus the
uniformizer at a finite point and the inverse uniformizer at infinity.
Agreement on constants and the parameter extends to every rational
function by polynomial evaluation and division.
-/
theorem charts (σ : K ≃+* K) (u : Option K) (f : RatFunc K) :
    laurent σ (place K u f)=place K (u.map σ) (rational σ f) := by
  let τ := laurent σ
  let g := rational σ
  have ⟨gx,gc,series⟩ := Lax641446.TowerConjugation.basic σ
  let A := τ.comp (place K u)
  let B := (place K (u.map σ)).comp g
  have sameC (a : K) : A (algebraMap K (RatFunc K) a)=B (algebraMap K (RatFunc K) a) := by
    change laurent σ _=place K _ (rational σ _)
    rw [gc,Lax641446.TowerLocalBasis.constants,Lax641446.TowerLocalBasis.constants,series,PowerSeries.map_C]; rfl
  have geometric : A RatFunc.X⁻¹=B RatFunc.X⁻¹ := by
    change laurent σ (place K u RatFunc.X⁻¹)=place K (u.map σ) (rational σ RatFunc.X⁻¹)
    rw [map_inv₀ (rational σ),gx]
    cases u with
    | none =>
      have x : atInfinity K RatFunc.X=incl K PowerSeries.X :=
        (RatFunc.coe_X (F:=K)).trans (PowerSeries.coe_X (R:=K)).symm
      change laurent σ (atInfinity K RatFunc.X⁻¹)=atInfinity K RatFunc.X⁻¹
      rw [map_inv₀,x,map_inv₀,series,PowerSeries.map_X]
    | some a =>
      change laurent σ (chart K a RatFunc.X⁻¹)=chart K (σ a) RatFunc.X⁻¹
      rw [(Lax641446.TowerParameter.expansions K a 0).1,(Lax641446.TowerParameter.expansions K (σ a) 0).1,series,map_add,PowerSeries.map_C,PowerSeries.map_X]; rfl
  have sameX : A RatFunc.X=B RatFunc.X := by simpa only [map_inv₀,inv_inj] using geometric
  have pp : A.comp (algebraMap (Polynomial K) (RatFunc K))=B.comp (algebraMap (Polynomial K) (RatFunc K)) := by
    apply Polynomial.ringHom_ext
    · intro x; exact sameC x
    · simpa only [RingHom.comp_apply,RatFunc.algebraMap_X] using sameX
  change A f=B f
  rw [←f.num_div_denom,map_div₀,map_div₀]
  exact congrArg₂ (· / ·) (RingHom.congr_fun pp f.num) (RingHom.congr_fun pp f.denom)

/--
---
conclusion: Lax641446.TowerConjugation.tower
---
Evaluate the tower in its own field using the transformed rational
coefficients and the same generators. All equations keep their
coefficients. Each monomial in the generators is therefore fixed.
-/
theorem tower (σ : K ≃+* K) {r n : ℕ} (L : Level K r n) (liftable : AllowsEvaluation L) :
    ∃ g : L.F →+* L.F,
      (∀ c, g (algebraMap (RatFunc K) L.F c)=algebraMap (RatFunc K) L.F (rational σ c)) ∧
      (∀ i, g (L.x i)=L.x i) ∧ ∀ u, g (L.basis u)=L.basis u := by
  let b := (algebraMap (RatFunc K) L.F).comp (rational σ)
  obtain ⟨g,coeff,gens⟩ := liftable L.F b L.x (by
    rw [L.initial]; simp only [b,RingHom.comp_apply,map_inv₀,(Lax641446.TowerConjugation.basic σ).1]) L.equations
  refine ⟨g,coeff,gens,fun u => ?_⟩
  rw [L.monomials,map_prod]; simp only [map_pow,gens]

end
end Lax641446Proofs.TowerConjugation
