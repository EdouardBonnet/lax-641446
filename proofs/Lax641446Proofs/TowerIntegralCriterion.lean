import Lax641446.TowerIntegralCriterion
import Mathlib.Tactic

namespace Lax641446Proofs.TowerIntegralCriterion
open Lax641446.TowerIntegral Module
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K]

/--
---
conclusion: Lax641446.TowerIntegralCriterion.nonnegative
---
A nonzero power series has finite natural order. A Laurent series
of nonnegative order is its power-series part multiplied by a
nonnegative power of the uniformizer. The zero series lies in the
power series ring as well.
-/
theorem nonnegative (f : LaurentSeries K) : f∈Set.range (incl K) ↔ 0≤f.order := by
  constructor
  · rintro ⟨a,rfl⟩
    by_cases z : a=0
    · simp [z]
    have ord : a.order=a.order.toNat := (ENat.natCast_toNat_eq_self.mpr (PowerSeries.order_eq_top.not.mpr z)).symm
    rw [Lax641446.TowerNorm.regular a a.order.toNat ord]; positivity
  · intro h
    exact ⟨PowerSeries.X^f.order.toNat*f.powerSeriesPart,LaurentSeries.X_order_mul_powerSeriesPart (Int.toNat_of_nonneg h)⟩

/--
---
conclusion: Lax641446.TowerIntegralCriterion.branch
---
The norm of an integral element is integral in the base field, so
its order, and hence the element's branch order, is nonnegative.
Conversely the regular elements form a subalgebra spanned over the
base power series by finitely many basis elements. Every element of
that finite algebra is integral.
-/
theorem branch {E I : Type} [Field E] [Fintype I] [Algebra (LaurentSeries K) E]
    [Algebra (PowerSeries K) E] [IsScalarTower (PowerSeries K) (LaurentSeries K) E]
    (b : Basis I (LaurentSeries K) E) (e : E ≃+* LaurentSeries K)
    (coordinates : ∀ x, e x∈Set.range (incl K) ↔ ∀ i, b.repr x i∈Set.range (incl K))
    (norm : ∀ x : E, x≠0 → (Algebra.norm (LaurentSeries K) x).order=(e x).order) (x : E) :
    IsIntegral (PowerSeries K) x ↔ e x∈Set.range (incl K) := by
  let R := PowerSeries K
  let F := LaurentSeries K
  let J := incl K
  let : Module.Finite F E := Module.Finite.of_basis b
  have scalar (a : R) : e (algebraMap R E a)∈Set.range J := by
    by_cases z : a=0
    · exact ⟨0,by simp [z]⟩
    have nz : algebraMap F E (J a)≠0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr
      ((map_ne_zero_iff J (IsFractionRing.injective R F)).mpr z)
    rw [IsScalarTower.algebraMap_apply R F E]
    apply (Lax641446.TowerIntegralCriterion.nonnegative _).mpr
    rw [←norm _ nz,Algebra.norm_algebraMap,HahnSeries.order_pow]
    exact nsmul_nonneg ((Lax641446.TowerIntegralCriterion.nonnegative (J a)).mp ⟨a,rfl⟩) _
  let ring := J.range.comap e.toRingHom
  let S : Subalgebra R E := {ring with algebraMap_mem' := scalar}
  have generated : S.toSubmodule=Submodule.span R (Set.range b) := by
    apply le_antisymm
    · intro t ht
      choose a ha using (coordinates t).mp ht
      rw [←b.sum_repr t]
      apply Submodule.sum_mem
      intro i _
      rw [←ha i]
      change (algebraMap R F (a i)) • b i∈_
      rw [IsScalarTower.algebraMap_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply (coordinates _).mpr
      intro j
      by_cases h : i=j
      · subst j; exact ⟨1,by simp⟩
      · exact ⟨0,by simp [h]⟩
  constructor
  · intro h
    by_cases z : x=0
    · exact ⟨0,by simp [z]⟩
    have intnorm : Algebra.norm F x∈Set.range J := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm F h)
    apply (Lax641446.TowerIntegralCriterion.nonnegative _).mpr
    rw [←norm _ z]; exact (Lax641446.TowerIntegralCriterion.nonnegative _).mp intnorm
  · intro h
    exact IsIntegral.of_mem_of_fg S (generated ▸ Submodule.fg_span (Set.finite_range b)) x h

/--
---
conclusion: Lax641446.TowerIntegralCriterion.product
---
Projection carries a monic annihilator to each coordinate. In the
other direction multiply the monic coordinate annihilators. After
projection to any coordinate its own factor vanishes.
-/
theorem product {R I : Type} [CommRing R] [Fintype I] (S : I → Type) [∀ i, CommRing (S i)]
    [∀ i, Algebra R (S i)] (x : ∀ i,S i) : IsIntegral R x ↔ ∀ i,IsIntegral R (x i) := by
  constructor
  · intro h i; exact h.map (Pi.evalAlgHom R S i)
  · intro h
    choose p monic root using h
    refine ⟨∏ i,p i,Polynomial.monic_prod_of_monic _ _ (fun i _ => monic i),?_⟩
    change Polynomial.aeval x (∏ i,p i)=0
    funext i
    rw [Polynomial.aeval_pi_apply₂]
    change (Polynomial.aeval (x i)) (∏ j,p j)=0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (root i)

end
end Lax641446Proofs.TowerIntegralCriterion
