import Lax641446.TowerNegativeRows
import Lax641446Proofs.TowerPolynomialData
import Lax641446Proofs.TowerPowerTest
import Mathlib.Tactic

namespace Lax641446Proofs.TowerNegativeRows
open Lax641446.TowerNegativeRows Lax641446.TowerIntegral Lax641446.TowerPolynomialData Polynomial
open Lax641446Proofs.TowerPolynomialData
open scoped Classical BigOperators
variable {F k : Type} [Field F] [Field k] {m : ℕ}

private theorem poly_product (ps : List (Dense F)) :
    Dense.poly (product ps)=(ps.map Dense.poly).prod := by
  induction ps with
  | nil => simp [product,Dense.poly]
  | cons a ps ih =>
    change Dense.poly (Dense.mul a (product ps))=_
    rw [poly_mul,ih]; rfl

private theorem den_poly (a : Fin m → Fraction F) :
    Dense.poly (denominator a)=∏ j,Dense.poly (a j).den := by
  rw [denominator,poly_product,List.map_ofFn,Fin.prod_ofFn]; rfl

private theorem clear_column (a : Fin m → Fraction F) (j : Fin m) :
    Dense.poly (column a j)*Dense.poly (a j).den=Dense.poly (a j).num*Dense.poly (denominator a) := by
  rw [column,poly_mul,poly_product,List.map_ofFn,Fin.prod_ofFn,den_poly,mul_assoc]
  congr 1
  let q (i : Fin m) := Dense.poly (a i).den
  have comp (i : Fin m) : Dense.poly (if i=j then [1] else (a i).den)=(if i=j then 1 else q i) := by
    split_ifs <;> simp [q,Dense.poly]
  simp_rw [Function.comp_apply,comp]
  rw [←Finset.prod_erase_mul Finset.univ (fun i => if i=j then (1:Polynomial F) else q i) (Finset.mem_univ j),if_pos rfl,mul_one]
  rw [←Finset.prod_erase_mul Finset.univ q (Finset.mem_univ j)]
  congr 1
  exact Finset.prod_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)

private theorem tr_map (φ : F →+* k) (p : Polynomial F) :
    (p.map φ).natTrailingDegree=p.natTrailingDegree := by
  by_cases z : p=0
  · simp [z]
  have nz : p.map φ≠0 := (Polynomial.map_eq_zero_iff φ.injective).not.mpr z
  apply le_antisymm
  · apply natTrailingDegree_le_of_ne_zero
    rw [coeff_map]
    exact (map_ne_zero_iff _ φ.injective).mpr (p.coeff_natTrailingDegree_ne_zero.mpr z)
  · apply le_natTrailingDegree nz
    intro i hi; rw [coeff_map,coeff_eq_zero_of_lt_natTrailingDegree hi,map_zero]

private theorem low (p : Polynomial F) (d h : ℕ) :
    (p=0 ∨ d≤h+p.natTrailingDegree) ↔ ∀ i : Fin (d-h),p.coeff i=0 := by
  constructor
  · rintro (zero | le) i
    · simp [zero]
    · exact coeff_eq_zero_of_lt_natTrailingDegree (by have := i.isLt; omega)
  · intro hz
    by_cases z : p=0
    · exact Or.inl z
    right
    have bound : d-h≤p.natTrailingDegree := le_natTrailingDegree z (fun i hi => hz ⟨i,hi⟩)
    omega

/--
---
conclusion: Lax641446.TowerNegativeRows.equations
---
Clear the product of the denominators in every column, then take the
weighted sum of their numerators. Its first coefficients must vanish
up to the denominator's trailing degree minus the allowed pole.
An injective embedding of constants preserves every polynomial order,
so the entries of the resulting linear system lie in the ground field.
-/
theorem equations [DecidableEq F] (φ : F →+* k) (a : Fin m → Fraction F)
    (valid : ∀ j,(a j).valid) (c : Fin m → F) (h : ℕ) :
    (incl k PowerSeries.X)^h*atParameter φ (∑ j,RatFunc.C (c j)*(a j).value)∈Set.range (incl k) ↔
      ∀ i : Fin (count a h), ∑ j, c j*entry a i j=0 := by
  let D := Dense.poly (denominator a)
  let P := ∑ j, C (c j)*Dense.poly (column a j)
  let J := algebraMap (Polynomial F) (RatFunc F)
  have Dnz : D≠0 := by
    unfold D
    rw [den_poly]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => valid j)
  have nz : J D≠0 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))).mpr Dnz
  have coord (j : Fin m) : (a j).value=J (Dense.poly (column a j))/J D := by
    change J (Dense.poly (a j).num)/J (Dense.poly (a j).den)=_
    have nonzero : J (Dense.poly (a j).den)≠0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))).mpr (valid j)
    rw [div_eq_div_iff nonzero nz,←map_mul,←map_mul,clear_column]
  have sum : (∑ j,RatFunc.C (c j)*(a j).value)=J P/J D := by
    simp only [coord,P,map_sum,map_mul,Finset.sum_div,mul_div_assoc,RatFunc.algebraMap_C,J]
  have base (p : Polynomial F) : atParameter φ (J p)=incl k (p.map φ : PowerSeries k) :=
    IsFractionRing.lift_algebraMap _ _
  rw [sum,map_div₀,base,base,
    Lax641446Proofs.TowerPowerTest.ratio (P.map φ) (D.map φ) ((Polynomial.map_eq_zero_iff φ.injective).not.mpr Dnz),
    Polynomial.map_eq_zero_iff φ.injective,tr_map,tr_map,low]
  have rows : count a h=D.natTrailingDegree-h := congrArg (·-h) (Lax641446Proofs.TowerPolynomialData.first_degree (denominator a) Dnz)
  rw [rows]
  simp only [P,finsetSum_coeff,coeff_C_mul,Lax641446Proofs.TowerPolynomialData.coefficient,entry]

private theorem length_product (ps : List (Dense F)) :
    (product ps).length≤1+(ps.map List.length).sum := by
  induction ps with
  | nil => simp [product]
  | cons a ps ih =>
    change (Dense.mul a (product ps)).length≤_
    have le := length_mul a (product ps)
    simp only [List.map_cons,List.sum_cons]
    omega

/--
---
conclusion: Lax641446.TowerNegativeRows.row_bound
---
The denominator list is a product of m input lists. Its length is
at most the sum of their lengths plus 1. The order scan and the pole
allowance can only reduce the number of rows that need testing.
-/
theorem row_bound [DecidableEq F] (a : Fin m → Fraction F) (h ℓ : ℕ)
    (sizes : ∀ j,(a j).den.length≤ℓ) : count a h≤1+m*ℓ := by
  have bound := length_product (List.ofFn fun j => (a j).den)
  rw [List.map_ofFn,Fin.sum_ofFn] at bound
  have cols : ∑ j,(a j).den.length≤m*ℓ := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => sizes j)
  have idx := List.findIdx_le_length (p:=fun c : F => decide (c≠0)) (xs:=denominator a)
  change (denominator a).findIdx _ - h≤_
  change (denominator a).length≤1+∑ j,(a j).den.length at bound
  omega

end Lax641446Proofs.TowerNegativeRows
