import Lax641446.TowerPowerColumns
import Lax641446Proofs.TowerNegativeRows
import Lax641446Proofs.TowerCompanionPowers
import Lax641446Proofs.TowerLocalBasis
import Mathlib.Tactic

namespace Lax641446Proofs.TowerPowerColumns
open Lax641446.TowerPolynomialData Lax641446.TowerField Lax641446.TowerCompanion
open Lax641446.TowerIntegral Lax641446.TowerPowerColumns Lax641446.TowerLocalBasis
open Lax641446.TowerInfinity Lax641446.TowerParameter
open Lax641446.TowerNegativeRows (atParameter)
open Lax641446Proofs.TowerPolynomialData
open Polynomial
noncomputable section
variable {F K : Type} [Field F] [Field K] {φ : F →+* K} {u : Option F}

private def Represents (φ : F →+* K) (u : Option F) (a : Fraction F) (x : RatFunc K) :=
  a.valid ∧ atParameter φ a.value=place K (u.map φ) x

variable {a b : Fraction F} {x y : RatFunc K}

private theorem Represents.add (A : Represents φ u a x) (B : Represents φ u b y) :
    Represents φ u (a.add b) (x+y) := by
  obtain ⟨v,h⟩ := add_spec _ _ A.1 B.1
  exact ⟨v,by rw [h,map_add,A.2,B.2,map_add]⟩

private theorem Represents.neg (A : Represents φ u a x) : Represents φ u a.neg (-x) := by
  obtain ⟨v,h⟩ := neg_spec _ A.1
  exact ⟨v,by rw [h,map_neg,A.2,map_neg]⟩

private theorem Represents.mul (A : Represents φ u a x) (B : Represents φ u b y) :
    Represents φ u (a.mul b) (x*y) := by
  obtain ⟨v,h⟩ := mul_spec _ _ A.1 B.1
  exact ⟨v,by rw [h,map_mul,A.2,B.2,map_mul]⟩

private theorem Represents.pow (A : Represents φ u a x) (e : ℕ) :
    Represents φ u (a.pow e) (x^e) := by
  obtain ⟨v,h⟩ := pow_spec _ A.1 e
  exact ⟨v,by rw [h,map_pow,A.2,map_pow]⟩

private theorem Represents.inv (A : Represents φ u a x) (nz : x≠0) :
    Represents φ u a.inv x⁻¹ := by
  have z : a.value≠0 := by
    intro eq
    apply nz
    apply (place K (u.map φ)).injective
    rw [← A.2,eq,map_zero,map_zero]
  obtain ⟨v,h⟩ := inv_spec _ z
  exact ⟨v,by rw [h,map_inv₀,A.2,map_inv₀]⟩

private theorem variable_spec (φ : F →+* K) (u : Option F) :
    Represents φ u (variableAt u) RatFunc.X⁻¹ := by
  have base (p : Polynomial F) : atParameter φ (algebraMap (Polynomial F) (RatFunc F) p) =
      incl K (p.map φ : PowerSeries K) := IsFractionRing.lift_algebraMap _ _
  cases u with
  | none =>
    have z : atInfinity K RatFunc.X=incl K PowerSeries.X :=
      (RatFunc.coe_X (F:=K)).trans (PowerSeries.coe_X (R:=K)).symm
    constructor
    · simp [variableAt,Fraction.valid,Dense.poly]
    · simp only [variableAt,Fraction.value,map_div₀,base,Option.map_none,place,map_inv₀,z]
      simp [Dense.poly,Polynomial.coe_X]
  | some a =>
    constructor
    · simp [variableAt,Fraction.valid,Dense.poly]
    · simp only [variableAt,Fraction.value,map_div₀,base,Option.map_some,place,
        (Lax641446.TowerParameter.expansions K (φ a) 0).1]
      simp [Dense.poly,Polynomial.coe_X,Polynomial.coe_C]

private theorem run (A : Represents φ u a x) (B : Represents φ u b y) (t : Term) :
    Represents φ u (Fraction.run a b t) (Term.value x y t) := by
  induction t with
  | zero =>
    obtain ⟨v,h⟩ := natural_spec ([] : Dense F)
    exact ⟨v,by rw [Fraction.run,h]; simp [Term.value,Dense.poly]⟩
  | one =>
    obtain ⟨v,h⟩ := natural_spec ([1] : Dense F)
    exact ⟨v,by rw [Fraction.run,h]; simp [Term.value,Dense.poly]⟩
  | first => exact A
  | reciprocal => exact B
  | add _ _ i j => exact i.add j
  | neg _ i => exact i.neg
  | mul _ _ i j => exact i.mul j

private theorem scale_spec (r : ℕ) (large : 1<r) (H e : ℕ) (φ : F →+* K) (u : Option F) :
    Represents φ u (factor r H e (variableAt u)) (scale K r H e) := by
  let v := (RatFunc.X : RatFunc K)⁻¹
  have trans : Transcendental K v := by
    change ¬IsAlgebraic K (RatFunc.X : RatFunc K)⁻¹
    rw [IsAlgebraic.inv_iff]
    exact RatFunc.transcendental_X
  have nz : (X^r-X : Polynomial K)≠0 := by
    have deg : (X^r-X : Polynomial K).natDegree=r := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using large),natDegree_X_pow]
    intro h; simp [h] at deg; omega
  have hn : v^r-v≠0 := by simpa using (map_ne_zero_iff _ (transcendental_iff_injective.mp trans)).mpr nz
  have V := variable_spec φ u
  have D : Represents φ u (((variableAt u).pow r).add (variableAt u).neg) (v^r-v) := by
    rw [sub_eq_add_neg]
    exact (V.pow r).add V.neg
  unfold scale Lax641446.TowerPowerColumns.factor
  rw [div_eq_mul_inv]
  exact (V.pow e).mul ((D.pow H).inv (pow_ne_zero _ hn))

/--
---
conclusion: Lax641446.TowerPowerColumns.local_column
---
Substitute the reciprocal parameter at infinity and the translated
parameter at each finite point. The companion expressions have the
same values after this substitution. Multiply each coordinate by the
power of its numerator monomial divided by the common denominator.
-/
theorem local_column (φ : F →+* K) (r : ℕ) (large : 1<r) (n : ℕ) (L : Level K r n)
    (q l H e : ℕ) (u : Option F) (j i : Index r n) :
    let a := column (by omega : 0<r) q l H e u j i
    a.valid ∧ atParameter φ a.value = place K (u.map φ)
      ((scale K r H e)^(q^l) * L.basis.repr ((L.basis i)^(q^l)) j) := by
  have V := (variable_spec φ u).inv (inv_ne_zero RatFunc.X_ne_zero)
  have nz := Lax641446Proofs.TowerCompanion.first_ne (K:=K) r large
  have A : Represents φ u (start r (variableAt u)) (rhs r RatFunc.X⁻¹) :=
    ((V.pow r).add V).inv (fun h => nz (by rw [rhs,h,inv_zero]))
  dsimp only
  rw [Lax641446Proofs.TowerCompanionPowers.coordinates r large n L q l j i]
  exact ((scale_spec r large H e φ u).pow (q^l)).mul (run A (A.inv nz) _)

end
end Lax641446Proofs.TowerPowerColumns
