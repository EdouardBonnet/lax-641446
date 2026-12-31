import Lax641446.TowerGroundMatrix
import Lax641446Proofs.TowerPackedColumns
import Lax641446Proofs.TowerDescent
import Lax641446Proofs.TowerJets
import Mathlib.Tactic

namespace Lax641446Proofs.TowerGroundMatrix
open Lax641446.TowerField Lax641446.TowerCompanion Lax641446.TowerPolynomialData
open Lax641446.TowerPackedColumns Lax641446.TowerPowerTest Lax641446.TowerGlobalSpace
open Lax641446.TowerMonomialBounds Lax641446.TowerNegativeRows Lax641446.TowerGroundMatrix
open Lax641446.TowerJets Lax641446.TowerIntegral Lax641446.TowerLocalBasis
open scoped Classical BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {F K : Type} [Field F] [Field K] [Algebra F K] {r n w : ℕ}

omit [Algebra F K] in
private theorem constant (φ : F →+* K) (u : Option F) (a : F) :
    atParameter φ (RatFunc.C a) = place K (u.map φ) (RatFunc.C (φ a)) := by
  have base (p : Polynomial F) : atParameter φ (algebraMap (Polynomial F) (RatFunc F) p) =
      incl K (p.map φ : PowerSeries K) := IsFractionRing.lift_algebraMap _ _
  have c : place K (u.map φ) (RatFunc.C (φ a))=incl K (PowerSeries.C (φ a)) :=
    Lax641446.TowerLocalBasis.constants (u.map φ) (φ a)
  rw [c,←RatFunc.algebraMap_C,base,Polynomial.map_C,Polynomial.coe_C]

variable [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
private theorem expression (large : 1<r) (L : Level K r n)
    (H : ℕ) (u : Option F) (x : Fin (r^n*w) → F) (j : Index r n) :
    let q := Fintype.card F
    let p := columns (by omega : 0<r) q H w u j
    (∀ a, (p a).valid) ∧
      atParameter (algebraMap F K) (∑ a, RatFunc.C (x a)*(p a).value) =
      place K (u.map (algebraMap F K)) (L.basis.repr ((sectionAt L H x)^(q^(steps r n q))) j) := by
  let q := Fintype.card F
  let p := columns (by omega : 0<r) q H w u j
  let φ := algebraMap F K
  have col (a : Fin (r^n*w)) := Lax641446.TowerPowerColumns.local_column φ r large n L q (steps r n q)
    H (decode r n w a).2.val u j (decode r n w a).1
  refine ⟨fun a => (col a).1,?_⟩
  rw [Lax641446.TowerPackedColumns.image L H (steps r n q) x j,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul,constant,map_mul (place K (u.map φ))]
  exact congrArg (_ * ·) (col a).2

/--
---
conclusion: Lax641446.TowerGroundMatrix.local_test
---
For each monomial coordinate substitute the computed linear
combination of the powered columns into the order test. Clearing
its denominators gives exactly the rows in the corresponding block.
The power is large enough to detect every negative branch order.
-/
theorem local_test [CharP K 2] [IsAlgClosed K]
    (s : ℕ) (positive : 0<s) (n H : ℕ) (L : Level K (2^s) n) (liftable : AllowsEvaluation L)
    (u : Option F) (bad : ∀ a, u=some a → a^(2^s)=a) (d : ℕ) (x : Fin ((2^s)^n*w) → F) :
    block (n:=n) (w:=w) (by positivity : 0<2^s) (Fintype.card F) H d u x ↔
      regularAt L (u.map (algebraMap F K)) d (sectionAt L H x) := by
  let r := 2^s
  let q := Fintype.card F
  let Q := q^(steps r n q)
  let φ := algebraMap F K
  have large : 1<r := one_lt_pow₀ (by decide) positive.ne'
  have big : limit r n<Q := (Lax641446.TowerPowerTest.linear_power F F (limit r n)).1
  have b : ∀ a, u.map φ=some a → a^r=a := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp ha
    rw [←map_pow,bad v hv]
  rw [Lax641446.TowerPowerTest.rational_coordinates s positive n L liftable (u.map φ) b d Q _ big]
  apply forall_congr'
  intro j
  obtain ⟨valid,eq⟩ := expression large L H u x j
  rw [←eq]
  exact (Lax641446.TowerNegativeRows.equations φ _ valid x (allowance r n+d*Q)).symm

theorem test_spec (pos : 0<r) (n H : ℕ) (x : Fin (r^n*width r H) → F) :
    test pos n H x=true ↔ constraints pos n H x := by
  unfold test
  exact @decide_eq_true_iff (constraints pos n H x) (by unfold constraints block; dsimp only; infer_instance)

/--
---
conclusion: Lax641446.TowerGroundMatrix.global_test
---
Every exceptional finite point belongs to the square ground field.
Test its block with allowance 0 and the block at infinity with
allowance r+1. All remaining points are regular for every numerator
vector. The Boolean test therefore characterizes the full global space.
-/
theorem global_test [CharP K 2] [IsAlgClosed K]
    (s : ℕ) (positive : 0<s) (size : Fintype.card F=(2^s)^2)
    (n H : ℕ) (L : Level K (2^s) n) (liftable : AllowsEvaluation L)
    (x : Fin ((2^s)^n*width (2^s) H) → F) :
    test (by positivity : 0<2^s) n H x=true ↔ allowed L (2^s+1) (sectionAt L H x) := by
  rw [test_spec]
  let φ := algebraMap F K
  have point := (Lax641446.TowerGlobalSpace.fixed_points (K:=K) s positive).2
  constructor
  · intro rows
    have reg (u : Option F) (bad : ∀ a, u=some a → a^(2^s)=a) :=
      (Lax641446.TowerGroundMatrix.local_test s positive n H L liftable u bad (pole (2^s) u) x).mp (rows u bad)
    refine ⟨?_,reg none (by simp)⟩
    intro a
    by_cases ha : a^(2^s)=a
    · have hq : a^(Fintype.card F)=a := by rw [size,pow_two,pow_mul,ha,ha]
      obtain ⟨v,hv⟩ := Lax641446.TowerDescent.fixed_scalar (F:=F) hq
      have vv : v^(2^s)=v := by apply φ.injective; rw [map_pow]; unfold φ; rw [hv,ha]
      rw [←hv]
      exact reg (some v) (by simpa using vv)
    · obtain ⟨σ,pack⟩ := Lax641446.TowerPackedColumns.packing_eq s positive n H L F
      rw [pack x]
      have outside : a^(2^s)+a≠0 := fun h => ha ((add_eq_zero_iff_eq_neg.mp h).trans (CharTwo.neg_eq a))
      exact Lax641446.TowerJets.ordinary s positive n L liftable _ H _ a outside ((point a).not.mpr ha)
  · intro hx u bad
    apply (Lax641446.TowerGroundMatrix.local_test s positive n H L liftable u bad (pole (2^s) u) x).mpr
    cases u with
    | none => exact hx.2
    | some a => exact hx.1 (φ a)

end
end Lax641446Proofs.TowerGroundMatrix
