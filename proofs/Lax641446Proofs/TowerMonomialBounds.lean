import Lax641446.TowerMonomialBounds
import Lax641446Proofs.TowerOrderGrowth
import Lax641446Proofs.TowerIntegralCriterion
import Lax641446Proofs.TowerPoleFiber
import Lax641446Proofs.TowerZeroFiber
import Lax641446Proofs.TowerNorm
import Lax641446Proofs.TowerPlaces
import Lax641446Proofs.TowerParameter
import Mathlib.Tactic

namespace Lax641446Proofs.TowerMonomialBounds
open Module Lax641446.TowerField Lax641446.TowerInfinity Lax641446.TowerIntegral Lax641446.TowerLocalBasis
open Lax641446.TowerMonomialBounds
open scoped Classical BigOperators TensorProduct
variable {K : Type} [Field K]

private theorem product_order {I : Type} (S : Finset I) (f : I → LaurentSeries K)
    (nz : ∏ i ∈ S,f i ≠0) : (∏ i ∈ S,f i).order=∑ i ∈ S,(f i).order := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi] at nz ⊢
    have nonzero := mul_ne_zero_iff.mp nz
    rw [HahnSeries.order_mul nonzero.1 nonzero.2,ih nonzero.2,Finset.sum_insert hi]

/--
---
conclusion: Lax641446.TowerMonomialBounds.branch
---
The r-fold increase per step bounds each pole by e times r to
the power n+1. Add the orders of all powers in the monomial.
The chosen power of the base parameter pays this sum in every branch.
-/
theorem branch (r : ℕ) (large : 1<r) (n e : ℕ) (t : LaurentSeries K) (ord : t.order=e)
    (y : Fin (n+1) → LaurentSeries K)
    (steps : ∀ i : Fin n, (y i.castSucc)^r+y i.castSucc=rhs r (y i.succ))
    (initial : |(rhs r (y (Fin.last n))).order|≤(r:ℤ)*e) (u : Fin n → Fin r) :
    t^(exponent r n)*(∏ j : Fin n, (y j.castSucc)^(u j:ℕ))∈Set.range (incl K) := by
  let A : ℤ := (r:ℤ)^(n+1)*e
  let f (i : Fin n) := (y i.castSucc)^(u i:ℕ)
  change t^(exponent r n)*(∏ i,f i)∈_
  apply (Lax641446Proofs.TowerIntegralCriterion.nonnegative _).mpr
  by_cases Z : t^(exponent r n)*(∏ i,f i)=0
  · simp [Z]
  have nz := mul_ne_zero_iff.mp Z
  have lower (i : Fin n) : -A≤(y i.castSucc).order := by
    apply (abs_le.mp ?_).1
    calc |(y i.castSucc).order| ≤ (r:ℤ)^n*|(rhs r (y (Fin.last n))).order| :=
           Lax641446Proofs.TowerOrderGrowth.generators r large n y steps i
         _ ≤ (r:ℤ)^n*((r:ℤ)*e) := mul_le_mul_of_nonneg_left initial (by positivity)
         _ = A := by simp only [A,pow_succ]; ring
  have term (i : Fin n) : -(A*r)≤(f i).order := by
    have le : ((u i).val:ℤ)≤r := by exact_mod_cast (u i).isLt.le
    have a : 0≤A := by dsimp [A]; positivity
    change _≤((y i.castSucc)^(u i:ℕ)).order
    rw [HahnSeries.order_pow,nsmul_eq_mul]
    calc -(A*r) ≤ ((u i).val:ℤ)*(-A) := by nlinarith [mul_nonneg (sub_nonneg.mpr le) a]
         _ ≤ _ := mul_le_mul_of_nonneg_left (lower i) (by positivity)
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => term i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  rw [HahnSeries.order_mul nz.1 nz.2,HahnSeries.order_pow,nsmul_eq_mul,ord,product_order _ _ nz.2]
  dsimp [A] at total
  unfold exponent
  push_cast
  linarith

private theorem map_rhs {F G : Type} [Field F] [Field G] (f : F →+* G) (r : ℕ) (x : F) :
    f (rhs r x)=rhs r (f x) := by simp only [rhs,map_inv₀,map_add,map_pow]

private theorem scalar_order {E I : Type} [Field E] [Fintype I] [Algebra (LaurentSeries K) E]
    (b : Basis I (LaurentSeries K) E) (φ : E ≃+* LaurentSeries K)
    (norm : ∀ z : E, z≠0 → (Algebra.norm (LaurentSeries K) z).order=(φ z).order)
    (z : LaurentSeries K) :
    (φ (algebraMap (LaurentSeries K) E z)).order=(Fintype.card I:ℤ)*z.order := by
  by_cases Z : z=0
  · simp [Z]
  have ne : algebraMap (LaurentSeries K) E z≠0 := (map_ne_zero_iff _ (algebraMap _ E).injective).mpr Z
  rw [←norm _ ne,Algebra.norm_algebraMap_of_basis b,HahnSeries.order_pow,nsmul_eq_mul]

private theorem fibre_field {E I : Type} [Field E] [Fintype I] [Algebra (LaurentSeries K) E]
    (b : Basis I (LaurentSeries K) E) (φ : E ≃+* LaurentSeries K)
    (coords : ∀ z : E, φ z∈Set.range (incl K) ↔ ∀ i, b.repr z i∈Set.range (incl K))
    (norm : ∀ z : E, z≠0 → (Algebra.norm (LaurentSeries K) z).order=(φ z).order)
    (r : ℕ) (large : 1<r) (n : ℕ) (y : Fin (n+1) → E) (x : LaurentSeries K)
    (init : y (Fin.last n)=algebraMap (LaurentSeries K) E x)
    (steps : ∀ i : Fin n, (y i.castSucc)^r+y i.castSucc=rhs r (y i.succ))
    (initial : |(rhs r x).order|≤r) (u : Fin n → Fin r) :
    regular (K:=K) ((incl K PowerSeries.X)^(exponent r n) • (∏ i : Fin n, (y i.castSucc)^(u i:ℕ))) := by
  let := ((algebraMap (LaurentSeries K) E).comp (incl K)).toAlgebra
  let : IsScalarTower (PowerSeries K) (LaurentSeries K) E := IsScalarTower.of_algebraMap_eq' rfl
  let g := φ.toRingHom.comp (algebraMap (LaurentSeries K) E)
  let t := incl K PowerSeries.X
  have ord : (g t).order=Fintype.card I := by
    rw [show (g t).order=_ from scalar_order b φ norm t,
      show t.order=1 from Lax641446Proofs.TowerNorm.regular _ 1 PowerSeries.order_X,mul_one]
  have first : |(rhs r (φ (y (Fin.last n)))).order|≤(r:ℤ)*Fintype.card I := by
    rw [init,show rhs r (φ (algebraMap (LaurentSeries K) E x)) = g (rhs r x) from (map_rhs g r x).symm,
      show (g (rhs r x)).order=_ from scalar_order b φ norm (rhs r x),abs_mul,
      abs_of_nonneg (Int.natCast_nonneg _),mul_comm (r:ℤ)]
    exact mul_le_mul_of_nonneg_left initial (Int.natCast_nonneg _)
  have jump (i : Fin n) : (φ (y i.castSucc))^r+φ (y i.castSucc)=rhs r (φ (y i.succ)) := by
    rw [←map_pow,←map_add,steps]
    exact map_rhs φ.toRingHom r _
  apply (Lax641446Proofs.TowerIntegralCriterion.branch b φ coords norm _).mpr
  rw [Algebra.smul_def,map_mul,map_prod]
  simp only [map_pow]
  exact branch r large n (Fintype.card I) (g t) ord (φ ∘ y) jump first u

private theorem base_bound [CharP K 2] (s : ℕ) (positive : 0<s) (a : Option K)
    (bad : ∀ z, a=some z → z^(2^s)=z) : |(rhs (2^s) (place K a RatFunc.X⁻¹)).order|≤(2^s:ℕ) := by
  let r := 2^s
  have large : 1<r := one_lt_pow₀ (by decide) positive.ne'
  have one : (1:ℤ)≤r := by exact_mod_cast large.le
  cases a with
  | none =>
    rw [show (rhs r (place K none RatFunc.X⁻¹)).order= -1 from
      (Lax641446Proofs.TowerPoleFiber.places (K:=K) s positive).1]
    simpa only [abs_neg,abs_one] using one
  | some a =>
    by_cases Z : a=0
    · subst a
      have atzero : place K (some 0) RatFunc.X⁻¹=incl K PowerSeries.X := by
        simpa only [place,map_zero,zero_add] using (Lax641446Proofs.TowerParameter.expansions K 0 0).1
      obtain ⟨b,_,eq,order,_,_⟩ := Lax641446Proofs.TowerPlaces.small r large
        (PowerSeries.X : PowerSeries K) PowerSeries.constantCoeff_X PowerSeries.X_ne_zero
      have deg : b.order=r := by simpa [PowerSeries.order_X] using order
      rw [atzero,eq,Lax641446Proofs.TowerNorm.regular b r deg,abs_of_nonneg (Int.natCast_nonneg _)]
    · rw [show (rhs r (place K (some a) RatFunc.X⁻¹)).order= -1 from
        (Lax641446Proofs.TowerPoleFiber.places s positive).2 a (bad a rfl) Z]
      simpa only [abs_neg,abs_one] using one

private theorem pull_regular {A S : Type} [CommRing A] [CommRing S]
    [Algebra (LaurentSeries K) A] [Algebra (LaurentSeries K) S]
    (e : A ≃ₐ[LaurentSeries K] S) (x : A) (h : regular (K:=K) (e x)) : regular (K:=K) x := by
  have same := RingHom.IsIntegralElem.map_iff
    (f:=(algebraMap (LaurentSeries K) A).comp (incl K)) (g:=e.toRingHom) (x:=x) e.injective
  have comm : e.toRingHom.comp ((algebraMap (LaurentSeries K) A).comp (incl K))=
      (algebraMap (LaurentSeries K) S).comp (incl K) := by ext a; exact e.commutes _
  rw [comm] at same
  exact same.mp h

private theorem zero_clears [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) (u : Fin n → Fin (2^s)) :
    letI := (Lax641446.TowerParameter.chart K 0).toAlgebra
    regular (K:=K) ((incl K PowerSeries.X)^(exponent (2^s) n) •
      (1 ⊗ₜ[RatFunc K] L.basis u : LaurentSeries K ⊗[RatFunc K] L.F)) := by
  let := (Lax641446.TowerParameter.chart K 0).toAlgebra
  let g : L.F →+* LaurentSeries K ⊗[RatFunc K] L.F := Algebra.TensorProduct.includeRight.toRingHom
  let r := 2^s
  have large : 1<r := one_lt_pow₀ (by decide) positive.ne'
  have first := base_bound (K:=K) s positive (some 0) (by
    intro z hz
    have eq := Option.some.inj hz
    subst z
    simp)
  change regular (K:=K) ((incl K PowerSeries.X)^(exponent r n) • g (L.basis u))
  obtain ⟨D,e,values,_,_⟩ := Lax641446Proofs.TowerZeroFiber.identify s positive n L liftable
  apply pull_regular e
  let (j : D.I) := ((algebraMap (LaurentSeries K) (D.E j)).comp (incl K)).toAlgebra
  change IsIntegral (PowerSeries K) _
  rw [Lax641446Proofs.TowerIntegralCriterion.product D.E]
  intro j
  have product : (e (g (L.basis u))) j=∏ l : Fin n, (D.y j l.castSucc)^(u l:ℕ) := by
    rw [L.monomials]
    simp only [map_prod,map_pow,Finset.prod_apply,Pi.pow_apply]
    exact Finset.prod_congr rfl fun l _ => congrArg (·^(u l:ℕ)) (values j l.castSucc)
  rw [map_smul,Pi.smul_apply,product]
  exact fibre_field (D.basis j) (D.chart j) (D.regular j) (D.norm j) r large n (D.y j) _
    (D.initial j) (D.steps j) first u

/--
---
conclusion: Lax641446.TowerMonomialBounds.exceptional
---
The zero fibre is a product of the previously constructed branches.
Every other exceptional fibre has one branch. Pull the regularity of
each scaled monomial back along the fibre isomorphism. On a scalar
from the Laurent base, the norm formula multiplies its order by the
local degree. This factor appears on both sides of the branch estimate.
-/
theorem exceptional [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L)
    (a : Option K) (bad : ∀ z, a=some z → z^(2^s)=z) :
    letI := (place K a).toAlgebra
    let b := (L.basis.baseChange (LaurentSeries K)).reindex (numbering (2^s) n)
    ∀ i, regular (K:=K) ((incl K PowerSeries.X)^(exponent (2^s) n) • b i) := by
  let r := 2^s
  have large : 1<r := one_lt_pow₀ (by decide) positive.ne'
  have first := base_bound s positive a bad
  let v := place K a
  let := v.toAlgebra
  let t := incl K PowerSeries.X
  let g : L.F →+* LaurentSeries K ⊗[RatFunc K] L.F := Algebra.TensorProduct.includeRight.toRingHom
  change ∀ i, regular (K:=K) (t^(exponent r n) • ((L.basis.baseChange (LaurentSeries K)).reindex (numbering r n)) i)
  intro i
  let u := (numbering r n).symm i
  rw [Basis.reindex_apply,Basis.baseChange_apply]
  change regular (K:=K) (t^(exponent r n) • g (L.basis u))
  by_cases zero : a=some 0
  · subst a
    exact zero_clears s positive n L liftable u
  · have pole : (rhs r (v RatFunc.X⁻¹)).order= -1 := by
      cases a with
      | none => exact (Lax641446Proofs.TowerPoleFiber.places (K:=K) s positive).1
      | some z => exact (Lax641446Proofs.TowerPoleFiber.places s positive).2 z (bad z rfl) (by simpa using zero)
    obtain ⟨D,e,values,_⟩ := Lax641446Proofs.TowerPoleFiber.identify s positive n L liftable v pole
    apply pull_regular e
    have product : e (g (L.basis u))=∏ l : Fin n, (D.y l.castSucc)^(u l:ℕ) := by
      rw [L.monomials]
      simp only [map_prod,map_pow]
      exact Finset.prod_congr rfl fun l _ => congrArg (·^(u l:ℕ)) (values l.castSucc)
    rw [map_smul,product]
    exact fibre_field D.basis D.chart D.regular D.norm r large n D.y _ D.initial D.steps first u

end Lax641446Proofs.TowerMonomialBounds
