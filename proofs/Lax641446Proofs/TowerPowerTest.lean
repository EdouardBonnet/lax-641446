import Lax641446.TowerPowerTest
import Lax641446Proofs.TowerMonomialBounds
import Mathlib.Tactic

namespace Lax641446Proofs.TowerPowerTest
open Module Lax641446.TowerField Lax641446.TowerLocalBasis Lax641446.TowerInfinity
open Lax641446.TowerIntegral Lax641446.TowerCoordinateBounds Lax641446.TowerMonomialBounds
open Lax641446Proofs.TowerMonomialBounds (scalar_order regular_equiv)
open Lax641446.TowerPowerTest Polynomial
open scoped BigOperators Classical TensorProduct
variable {K : Type} [Field K]

private theorem poly_order (p : Polynomial K) (nz : p≠0) :
    (incl K (p : PowerSeries K)).order=p.natTrailingDegree := by
  apply Lax641446.TowerNorm.regular
  apply PowerSeries.order_eq_nat.mpr
  simp only [Polynomial.coeff_coe]
  exact ⟨p.coeff_natTrailingDegree_ne_zero.mpr nz,fun _ hi => coeff_eq_zero_of_lt_natTrailingDegree hi⟩

theorem ratio (p q : Polynomial K) (nz : q≠0) (h : ℕ) :
    (incl K PowerSeries.X)^h*(incl K (p : PowerSeries K)/incl K (q : PowerSeries K))∈Set.range (incl K) ↔
      p=0 ∨ q.natTrailingDegree≤h+p.natTrailingDegree := by
  by_cases P : p=0
  · subst p
    constructor
    · intro _; exact Or.inl rfl
    · intro _; exact ⟨0,by simp⟩
  have nonzero (a : Polynomial K) (A : a≠0) : incl K (a : PowerSeries K)≠0 :=
    (map_ne_zero_iff (incl K) (IsFractionRing.injective (PowerSeries K) (LaurentSeries K))).mpr
      ((map_ne_zero_iff Polynomial.coeToPowerSeries.ringHom (Polynomial.coe_injective K)).mpr A)
  let t := incl K PowerSeries.X
  have tne : t≠0 := (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries K) (LaurentSeries K))).mpr PowerSeries.X_ne_zero
  have torder : t.order=1 := Lax641446.TowerNorm.regular _ 1 PowerSeries.order_X
  let a := incl K (p : PowerSeries K)
  let b := incl K (q : PowerSeries K)
  have A : a≠0 := nonzero p P
  have B : b≠0 := nonzero q nz
  have C : a/b≠0 := div_ne_zero A B
  have o := HahnSeries.order_mul C B
  rw [div_mul_cancel₀ _ B] at o
  change t^h*(a/b)∈_ ↔ _
  rw [Lax641446.TowerIntegralCriterion.nonnegative,HahnSeries.order_mul (pow_ne_zero _ tne) C,
    HahnSeries.order_pow,nsmul_eq_mul,torder,mul_one]
  have left : a.order=p.natTrailingDegree := poly_order p P
  have right : b.order=q.natTrailingDegree := poly_order q nz
  have val : (a/b).order=(p.natTrailingDegree:ℤ)-q.natTrailingDegree := by omega
  rw [val,or_iff_right P]
  omega

/--
---
conclusion: Lax641446.TowerPowerTest.cleared
---
At a finite point translate the numerator and denominator of the
reciprocal rational function. At infinity use the unshifted pair in
the original parameter. The Laurent order of each nonzero polynomial
is its smallest occupied exponent, so their difference tests the
allowed pole exactly.
-/
theorem cleared (u : Option K) (f : RatFunc K) (h : ℕ) :
    (incl K PowerSeries.X)^h*place K u f∈Set.range (incl K) ↔ passes u f h := by
  cases u with
  | none =>
    have eq : place K none f=incl K (f.num : PowerSeries K)/incl K (f.denom : PowerSeries K) := by
      conv_lhs => rw [←f.num_div_denom,map_div₀]
      exact congrArg₂ (·/·) (RatFunc.coe_coe f.num).symm (RatFunc.coe_coe f.denom).symm
    rw [eq]
    exact ratio f.num f.denom f.denom_ne_zero h
  | some a =>
    let g := Lax641446.TowerParameter.reciprocal K f
    let v := Lax641446.TowerNormPolynomial.finitePoint a
    have base (p : Polynomial K) : v (algebraMap (Polynomial K) (RatFunc K) p)=incl K (taylor a p : PowerSeries K) :=
      IsFractionRing.lift_algebraMap _ _
    change (incl K PowerSeries.X)^h*v g∈_ ↔ _
    conv_lhs => rw [←g.num_div_denom,map_div₀,base,base]
    exact ratio (taylor a g.num) (taylor a g.denom)
      ((map_ne_zero_iff (taylorEquiv a).toRingHom (taylor_injective a)).mpr g.denom_ne_zero) h

/--
---
conclusion: Lax641446.TowerPowerTest.linear_power
---
Choose the first field-size power above M+1. Its exponent is at most
the field size times M+1. The corresponding iterated Frobenius is a
linear endomorphism of every algebra over the finite constant field.
-/
theorem linear_power (F E : Type) [Field F] [Fintype F] [CommRing E] [Algebra F E] (M : ℕ) :
    let q := Fintype.card F
    let Q := q^(powerIndex q M)
    M<Q ∧ Q≤q*(M+1) ∧ ∃ g : E →ₗ[F] E, ∀ x, g x=x^Q := by
  let q := Fintype.card F
  let k := powerIndex q M
  have big : 1<q := Fintype.one_lt_card
  have lt : M<q^k := (Nat.lt_succ_self _).trans (Nat.lt_pow_succ_log_self big (M+1))
  have le : q^k≤q*(M+1) := by
    rw [show k=Nat.log q (M+1)+1 by rfl,pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left q (Nat.pow_log_le_self q (Nat.succ_ne_zero M))
  refine ⟨lt,le,((FiniteField.frobeniusAlgHom F E)^k).toLinearMap,fun x => ?_⟩
  change ((FiniteField.frobeniusAlgHom F E)^k) x = x^(q^k)
  rw [AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate]

private theorem field_test {E I : Type} [Field E] [Fintype I] [Algebra (LaurentSeries K) E]
    (b : Basis I (LaurentSeries K) E) (φ : E ≃+* LaurentSeries K)
    (coords : ∀ z : E, φ z∈Set.range (incl K) ↔ ∀ i, b.repr z i∈Set.range (incl K))
    (norm : ∀ z : E, z≠0 → (Algebra.norm (LaurentSeries K) z).order=(φ z).order)
    (S Q : ℕ) (large : Fintype.card I*S<Q) (y : E)
    (h : regular (K:=K) ((incl K PowerSeries.X)^S • y^Q)) : regular (K:=K) y := by
  let := ((algebraMap (LaurentSeries K) E).comp (incl K)).toAlgebra
  let : IsScalarTower (PowerSeries K) (LaurentSeries K) E := IsScalarTower.of_algebraMap_eq' rfl
  let T := LaurentSeries K
  let t := incl K PowerSeries.X
  let z := φ (algebraMap T E t)
  have ord : z.order=Fintype.card I := by
    rw [show z.order=_ from scalar_order b φ norm t,
      show t.order=1 from Lax641446.TowerNorm.regular _ 1 PowerSeries.order_X,mul_one]
  have tnz : t≠0 := (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries K) T)).mpr PowerSeries.X_ne_zero
  have zz : z≠0 := (map_ne_zero_iff _ φ.injective).mpr ((map_ne_zero_iff _ (algebraMap T E).injective).mpr tnz)
  have reg := Lax641446.TowerIntegralCriterion.branch b φ coords norm
  apply (reg y).mpr
  apply (Lax641446.TowerIntegralCriterion.nonnegative _).mpr
  by_cases zero : y=0
  · simp [zero]
  have Y : φ y≠0 := (map_ne_zero_iff _ φ.injective).mpr zero
  have scaled := (Lax641446.TowerIntegralCriterion.nonnegative _).mp ((reg _).mp h)
  rw [Algebra.smul_def,map_pow,map_mul,map_pow,map_pow] at scaled
  change 0≤(z^S*(φ y)^Q).order at scaled
  rw [HahnSeries.order_mul (pow_ne_zero S zz) (pow_ne_zero Q Y),HahnSeries.order_pow,
    HahnSeries.order_pow,ord,nsmul_eq_mul,nsmul_eq_mul] at scaled
  by_contra! neg
  have small : (φ y).order≤ -1 := by omega
  have cost := mul_le_mul_of_nonneg_left small (Int.natCast_nonneg Q)
  have sep : (Fintype.card I:ℤ)*S<Q := by exact_mod_cast large
  nlinarith

private theorem zero_test [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) (S Q : ℕ) (large : (2^s)^n*S<Q) :
    letI := (Lax641446.TowerParameter.chart K 0).toAlgebra
    ∀ y : LaurentSeries K ⊗[RatFunc K] L.F,
      regular (K:=K) ((incl K PowerSeries.X)^S • y^Q) → regular (K:=K) y := by
  let := (Lax641446.TowerParameter.chart K 0).toAlgebra
  change ∀ y : LaurentSeries K ⊗[RatFunc K] L.F, regular (K:=K) (_ • y^Q) → regular (K:=K) y
  intro y h
  obtain ⟨D,e,_,_,_⟩ := Lax641446.TowerZeroFiber.identify s positive n L liftable
  apply (regular_equiv e _).mp
  have H := (regular_equiv e _).mpr h
  rw [map_smul,map_pow] at H
  let (j : D.I) := ((algebraMap (LaurentSeries K) (D.E j)).comp (incl K)).toAlgebra
  change IsIntegral (PowerSeries K) _ at H ⊢
  rw [Lax641446.TowerIntegralCriterion.product D.E] at H ⊢
  intro j
  have deg : Fintype.card (D.J j)≤(2^s)^n := by
    rw [←D.degree]
    exact Finset.single_le_sum (f:=fun k => Fintype.card (D.J k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact field_test (D.basis j) (D.chart j) (D.regular j) (D.norm j) S Q
    ((Nat.mul_le_mul_right S deg).trans_lt large) (e y j) (H j)

/--
---
conclusion: Lax641446.TowerPowerTest.unscale
---
In each branch the parameter has order equal to the local degree,
which is at most the total degree. A pole of order at least 1 survives
raising to the indicated power and then multiplying by the indicated
parameter power. Apply this in every branch of the exceptional fibre.
-/
theorem unscale [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ) (L : Level K (2^s) n)
    (liftable : AllowsEvaluation L) (u : Option K) (bad : ∀ a, u=some a → a^(2^s)=a)
    (S Q : ℕ) (large : (2^s)^n*S<Q) :
    letI := (place K u).toAlgebra
    ∀ y : LaurentSeries K ⊗[RatFunc K] L.F,
      regular (K:=K) ((incl K PowerSeries.X)^S • y^Q) → regular (K:=K) y := by
  by_cases zero : u=some 0
  · subst u
    exact zero_test s positive n L liftable S Q large
  let v := place K u
  let := v.toAlgebra
  have pole : (rhs (2^s) (v RatFunc.X⁻¹)).order= -1 := by
    cases u with
    | none => exact (Lax641446.TowerPoleFiber.places (K:=K) s positive).1
    | some a => exact (Lax641446.TowerPoleFiber.places s positive).2 a (bad a rfl) (by simpa using zero)
  obtain ⟨D,e,_,_⟩ := Lax641446.TowerPoleFiber.identify s positive n L liftable v pole
  change ∀ y : LaurentSeries K ⊗[RatFunc K] L.F, regular (K:=K) (_ • y^Q) → regular (K:=K) y
  intro y h
  have H := (regular_equiv e _).mpr h
  rw [map_smul,map_pow] at H
  exact (regular_equiv e _).mp (field_test D.basis D.chart D.regular D.norm S Q
    (by simpa only [Fintype.card_fun,Fintype.card_fin] using large) (e y) H)

/--
---
conclusion: Lax641446.TowerPowerTest.criterion
---
Regular elements have regular powers and therefore satisfy the
cofactor denominator bound. Conversely, bounded coordinates of a
power make it integral after multiplying by the two clearance factors.
The power test then removes these factors at every exceptional branch.
-/
theorem criterion [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ) (L : Level K (2^s) n)
    (liftable : AllowsEvaluation L) (u : Option K) (bad : ∀ a, u=some a → a^(2^s)=a) (Q : ℕ) :
    letI := (place K u).toAlgebra
    let r := 2^s
    let N := r^n
    let B := exponent r n
    let H := (N-1)*B
    let b := (L.basis.baseChange (LaurentSeries K)).reindex (numbering r n)
    N*(H+B)<Q → ∀ y, regular (K:=K) y ↔ within b H (y^Q) := by
  let := (place K u).toAlgebra
  let r := 2^s
  let N := r^n
  let B := exponent r n
  let H := (N-1)*B
  let t := incl K PowerSeries.X
  let b := (L.basis.baseChange (LaurentSeries K)).reindex (numbering r n)
  change N*(H+B)<Q → ∀ y, regular (K:=K) y ↔ within b H (y^Q)
  intro large y
  have clear := Lax641446.TowerMonomialBounds.exceptional s positive n L liftable u bad
  have bounds := Lax641446.TowerCoordinateBounds.exceptional s positive n L liftable u bad B clear
  constructor
  · intro h
    let := ((algebraMap (LaurentSeries K) (LaurentSeries K ⊗[RatFunc K] L.F)).comp (incl K)).toAlgebra
    exact bounds.2 _ ((show IsIntegral (PowerSeries K) y from h).pow Q)
  · intro h
    apply Lax641446.TowerPowerTest.unscale s positive n L liftable u bad (H+B) Q large
    have inCoords : within b 0 (t^H • y^Q) := by
      simpa only [within,pow_zero,one_mul,map_smul,Finsupp.smul_apply,smul_eq_mul] using h
    have integral := bounds.1 _ inCoords
    simpa only [t,←mul_smul,←pow_add,add_comm B H] using integral

private theorem base_coordinate {r n : ℕ} (L : Level K r n) (u : Option K) (x : L.F) (i : Fin (r^n)) :
    letI := (place K u).toAlgebra
    let b := (L.basis.baseChange (LaurentSeries K)).reindex (numbering r n)
    b.repr (1 ⊗ₜ[RatFunc K] x) i=place K u (L.basis.repr x ((numbering r n).symm i)) := by
  let := (place K u).toAlgebra
  dsimp only
  rw [Basis.repr_reindex_apply,Basis.baseChange_repr_tmul]
  simp [Algebra.smul_def]
  rfl

/--
---
conclusion: Lax641446.TowerPowerTest.rational_coordinates
---
Raising the shifted pure tensor to a power raises its global field
element to that power and multiplies the base shift by the exponent.
The monomial coordinates after scalar extension are precisely the
rational coordinates of that global power, evaluated at the base point.
-/
theorem rational_coordinates [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ) (L : Level K (2^s) n)
    (liftable : AllowsEvaluation L) (u : Option K) (bad : ∀ a, u=some a → a^(2^s)=a)
    (d Q : ℕ) (x : L.F) :
    let r := 2^s
    let N := r^n
    let B := exponent r n
    let H := (N-1)*B
    N*(H+B)<Q → (Lax641446.TowerJets.regularAt L u d x ↔ ∀ j,
      (incl K PowerSeries.X)^(H+d*Q)*place K u (L.basis.repr (x^Q) j) ∈ Set.range (incl K)) := by
  let r := 2^s
  let N := r^n
  let B := exponent r n
  let H := (N-1)*B
  let v := place K u
  let := v.toAlgebra
  let T := LaurentSeries K
  let t := incl K PowerSeries.X
  let ix := numbering r n
  let b := (L.basis.baseChange T).reindex ix
  let g : L.F →+* T ⊗[RatFunc K] L.F := Algebra.TensorProduct.includeRight.toRingHom
  change N*(H+B)<Q → (regular (K:=K) (t^d • g x) ↔ _)
  intro large
  rw [Lax641446.TowerPowerTest.criterion s positive n L liftable u bad Q large]
  have eq (i : Fin N) : t^H*(b.repr ((t^d • g x)^Q)) i=
      t^(H+d*Q)*v (L.basis.repr (x^Q) (ix.symm i)) := by
    have shift : (t^d • g x)^Q = t^(d*Q) • g (x^Q) := by rw [_root_.smul_pow,pow_mul t d Q,map_pow g x Q]
    have base : (b.repr (g (x^Q))) i = v (L.basis.repr (x^Q) (ix.symm i)) :=
      base_coordinate L u (x^Q) i
    rw [shift,map_smul,Finsupp.smul_apply,smul_eq_mul,base,←mul_assoc,←pow_add]
  change (∀ i,t^H*(b.repr ((t^d • g x)^Q)) i∈_) ↔ _
  simp_rw [eq]
  constructor
  · intro h j
    simpa only [Equiv.symm_apply_apply] using h (ix j)
  · intro h i
    exact h (ix.symm i)

/--
---
conclusion: Lax641446.TowerPowerTest.polynomial_test
---
Apply the finite numerator and denominator order test to every rational
monomial coefficient of the chosen global power.
-/
theorem polynomial_test [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ) (L : Level K (2^s) n)
    (liftable : AllowsEvaluation L) (u : Option K) (bad : ∀ a, u=some a → a^(2^s)=a)
    (d Q : ℕ) (x : L.F) :
    let r := 2^s
    let N := r^n
    let B := exponent r n
    let H := (N-1)*B
    N*(H+B)<Q → (Lax641446.TowerJets.regularAt L u d x ↔ ∀ j,
      passes u (L.basis.repr (x^Q) j) (H+d*Q)) := by
  dsimp only
  intro large
  rw [Lax641446.TowerPowerTest.rational_coordinates s positive n L liftable u bad d Q x large]
  exact forall_congr' fun _ => Lax641446.TowerPowerTest.cleared _ _ _

end Lax641446Proofs.TowerPowerTest
