import Lax641446.TowerPoleFiber
import Mathlib.Tactic

namespace Lax641446Proofs.TowerPoleFiber
open Lax641446.TowerIntegral Lax641446.TowerInfinity Lax641446.TowerParameter
open Lax641446.TowerField Lax641446.TowerRamifiedRun
open scoped Classical TensorProduct BigOperators
noncomputable section
variable {K : Type} [Field K]

private theorem pole_of_inverse {x : LaurentSeries K} {u : PowerSeries K}
    (ord : u.order=1) (eq : x⁻¹=incl K u) : x.order= -1 := by
  have one : (x⁻¹).order=1 := eq ▸ Lax641446.TowerNorm.regular u 1 ord
  have nz : x≠0 := by intro h; simp [h] at one
  have sum := HahnSeries.order_mul nz (inv_ne_zero nz)
  rw [mul_inv_cancel₀ nz,HahnSeries.order_one,one] at sum
  omega

/--
---
conclusion: Lax641446.TowerPoleFiber.places
---
At infinity the reciprocal of the right side is the uniformizer plus
its rth power, of order 1. At a nonzero fixed residue the reciprocal
has the order of the difference between the base variable and that
residue, again 1.
-/
theorem places [CharP K 2] (s : ℕ) (positive : 0<s) :
    (rhs (2^s) (atInfinity K RatFunc.X⁻¹)).order= -1 ∧
    ∀ a : K, a^(2^s)=a → a≠0 → (rhs (2^s) (chart K a RatFunc.X⁻¹)).order= -1 := by
  let r := 2^s
  have large : 1<r := one_lt_pow₀ (by decide) positive.ne'
  constructor
  · have base : atInfinity K RatFunc.X=incl K PowerSeries.X :=
      (RatFunc.coe_X (F:=K)).trans (PowerSeries.coe_X (R:=K)).symm
    let u : PowerSeries K := PowerSeries.X^r+PowerSeries.X
    have ord : u.order=1 := by
      apply (PowerSeries.order_eq_nat (n:=1)).mpr
      constructor
      · simp [u,PowerSeries.coeff_X_pow,show 1≠r by omega]
      · intro n hn; have e : n=0 := by omega
        simp [u,e,show r≠0 by omega]
    apply pole_of_inverse ord
    simp [rhs,base,u,r]
  · intro a fixed nz
    obtain ⟨u,ord,eq⟩ := Lax641446.TowerPlaces.at_residue s positive a fixed nz
      (PowerSeries.X : PowerSeries K) PowerSeries.constantCoeff_X PowerSeries.X_ne_zero
    rw [(Lax641446.TowerParameter.expansions K a 0).1,map_add]
    exact pole_of_inverse (ord.trans PowerSeries.order_X) eq

/--
---
conclusion: Lax641446.TowerPoleFiber.identify
---
Evaluate the global field in the iterated ramified extension. The
image of its scalar extension contains every reciprocal generator
and therefore the entire integral basis. Both sides have degree
r to the n, so evaluation is an isomorphism. The norm and order
formulas on the constructed branch now apply to global functions.
-/
theorem identify [CharP K 2] (s : ℕ) (positive : 0<s) (n : ℕ) (L : Level K (2^s) n)
    (liftable : AllowsEvaluation L) (v : RatFunc K →+* LaurentSeries K) (first : (rhs (2^s) (v RatFunc.X⁻¹)).order= -1) :
    letI := v.toAlgebra
    ∃ (D : Run K (2^s) n (v RatFunc.X⁻¹))
      (e : LaurentSeries K ⊗[RatFunc K] L.F ≃ₐ[LaurentSeries K] D.E),
      (∀ i, e (1 ⊗ₜ[RatFunc K] L.x i)=D.y i) ∧
      ∀ f : L.F, f≠0 → (v (Algebra.norm (RatFunc K) f)).order=(D.chart (e (1 ⊗ₜ[RatFunc K] f))).order := by
  let _ := v.toAlgebra
  obtain ⟨D⟩ := Lax641446.TowerRamifiedRun.construct s positive n (v RatFunc.X⁻¹) first
  let vb := (algebraMap (LaurentSeries K) D.E).comp v
  let _ := vb.toAlgebra
  have : IsScalarTower (RatFunc K) (LaurentSeries K) D.E := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨φ,base,hx⟩ := liftable D.E vb D.y D.initial D.steps
  let ψ : L.F →ₐ[RatFunc K] D.E := {φ with commutes' := base}
  let g := ψ.liftEquiv (RatFunc K) (LaurentSeries K) L.F D.E
  have pure (f : L.F) : g (1 ⊗ₜ[RatFunc K] f)=φ f := by simp [g,ψ]
  let u (i : Fin n → Fin (2^s)) : L.F := ∏ j : Fin n, (L.x j.castSucc)⁻¹^(i j:ℕ)
  have column (i) : g (1 ⊗ₜ[RatFunc K] u i)=D.basis i := by
    rw [pure,D.monomials]; simp only [u,map_prod,map_pow,map_inv₀,hx]
  have onto : Function.Surjective g := by
    intro t
    refine ⟨∑ i,D.basis.repr t i • (1 ⊗ₜ[RatFunc K] u i),?_⟩
    simp only [map_sum,map_smul,column,D.basis.sum_repr]
  let : Module.Finite (LaurentSeries K) (LaurentSeries K ⊗[RatFunc K] L.F) := Module.Finite.of_basis (L.basis.baseChange (LaurentSeries K))
  let : Module.Finite (LaurentSeries K) D.E := Module.Finite.of_basis D.basis
  have dim := (Module.finrank_eq_card_basis (L.basis.baseChange (LaurentSeries K))).trans (Module.finrank_eq_card_basis D.basis).symm
  have inj : Function.Injective g := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=g.toLinearMap) dim).mpr onto
  let e := AlgEquiv.ofBijective g ⟨inj,onto⟩
  refine ⟨D,e,fun i => (pure _).trans (hx i),fun f nz => ?_⟩
  let : Module.Finite (RatFunc K) L.F := Module.Finite.of_basis L.basis
  have result := (Lax641446.TowerFiber.norm (R:=RatFunc K) (T:=LaurentSeries K) f).symm.trans
    (Algebra.norm_eq_of_algEquiv e (1 ⊗ₜ[RatFunc K] f)).symm
  have nz' : e (1 ⊗ₜ[RatFunc K] f)≠0 := (pure f) ▸ (map_ne_zero_iff φ φ.injective).mpr nz
  exact (congrArg HahnSeries.order result).trans (D.norm _ nz')

end
end Lax641446Proofs.TowerPoleFiber
