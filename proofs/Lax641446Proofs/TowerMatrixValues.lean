import Lax641446.TowerMatrixValues
import Lax641446Proofs.TowerGroundMatrix
import Mathlib.Tactic

namespace Lax641446Proofs.TowerMatrixValues
open Lax641446.TowerField Lax641446.TowerZeroCount Lax641446.TowerPackedColumns
open Lax641446.TowerMatrixValues Lax641446.TowerIntegral Lax641446.TowerParameter
open Lax641446.TowerLocalBasis Lax641446.TowerPowerColumns
open scoped Classical BigOperators
noncomputable section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

omit [Algebra F K] in
private theorem inv_series (p : PowerSeries K) (h : p.constantCoeff ≠ 0) :
    ∃ u : PowerSeries K, incl K u=(incl K p)⁻¹ ∧ u.constantCoeff=p.constantCoeff⁻¹ := by
  have v := PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.mk0 _ h)
  let y := (↑(v.unit⁻¹) : PowerSeries K)
  have inv : y*p=1 := by
    change (↑(v.unit⁻¹) : PowerSeries K)*↑v.unit=1
    exact Units.inv_mul _
  refine ⟨y,eq_inv_of_mul_eq_one_left ?_,eq_inv_of_mul_eq_one_left ?_⟩ <;> rw [← map_mul,inv,map_one]

variable [Fintype F] [CharP F 2] {s n w : ℕ} {L : Level K (2^s) n}

private theorem chart_scale (D : Atlas F s n L) (j : Positions F s n) (H e : ℕ) :
    let a := D.tuple j (Fin.last n)
    let φ := algebraMap F K
    ∃ p : PowerSeries K,
      chart K (φ j.1.val) (scale K (2^s) H e) = incl K p ∧
      p.constantCoeff = φ (a^e / (a^(2^s)-a)^H) := by
  let φ := algebraMap F K
  let a := j.1.val
  let t := PowerSeries.C (φ a)+PowerSeries.X
  let p := (t^(2^s)-t)^H
  have non : a^(2^s)+a≠0 := (Finset.mem_filter.mp j.1.property).2
  have diff : a^(2^s)-a≠0 := by rwa [sub_eq_add_neg,CharTwo.neg_eq]
  have ct : t.constantCoeff=φ a := by simp [t]
  have den : p.constantCoeff=φ ((a^(2^s)-a)^H) := by simp only [p,map_pow,map_sub,ct]
  have hn : p.constantCoeff≠0 := den ▸ (map_ne_zero_iff _ φ.injective).mpr (pow_ne_zero _ diff)
  obtain ⟨u,hu,cu⟩ := inv_series p hn
  refine ⟨t^e*u,?_,?_⟩
  · have h : chart K (φ a) RatFunc.X⁻¹=incl K t := (Lax641446.TowerParameter.expansions K (φ a) 0).1
    unfold scale
    rw [map_div₀,map_pow,map_pow,map_sub,map_pow,h,div_eq_mul_inv,map_mul,hu]
    simp only [p,map_pow,map_sub]
  · rw [map_mul,map_pow,cu,ct,den,D.initial,map_div₀,div_eq_mul_inv]
    simp only [map_pow,φ,a]

private theorem summand (D : Atlas F s n L) (H : ℕ) (j : Positions F s n)
    (x : Fin ((2^s)^n*w) → F) (a : Fin ((2^s)^n*w)) :
    let z := decode (2^s) n w a
    let φ := algebraMap F K
    ∃ p : PowerSeries K, D.branch j ((RatFunc.C (φ (x a)) * scale K (2^s) H z.2.val) • L.basis z.1)
      = incl K p ∧ p.constantCoeff=φ (x a * entry (2^s) n H w (D.tuple j) a) := by
  let z := decode (2^s) n w a
  let φ := algebraMap F K
  choose y cy hy using D.generators j
  obtain ⟨p,hp,cp⟩ := chart_scale D j H z.2.val
  let c := PowerSeries.C (φ (x a))
  have hc : chart K (φ j.1.val) (RatFunc.C (φ (x a)))=incl K c :=
    Lax641446.TowerLocalBasis.constants (some (φ j.1.val)) _
  refine ⟨(c*p)*∏ i : Fin n, y i.castSucc^(z.1 i).val,?_,?_⟩
  · rw [Algebra.smul_def,map_mul,D.scalars,map_mul,hc,hp,L.monomials]
    simp only [map_mul,map_prod,map_pow,hy,z]
  · simp only [map_mul,map_prod,map_pow,c,PowerSeries.constantCoeff_C,cp,cy,entry,z,φ,mul_assoc]

/--
---
conclusion: Lax641446.TowerMatrixValues.formula
---
The constant term of the translated denominator is nonzero at
every rational evaluation tuple. Its inverse has reciprocal constant
term. Multiplying the powers of the generator series and taking
constant terms gives the explicit row of the evaluation matrix.
-/
theorem formula (s n H w : ℕ) (L : Level K (2^s) n)
    (D : Atlas F s n L) (x : Fin ((2^s)^n*w) → F) (j : Positions F s n) :
    residue D (sectionAt L H x) j =
      algebraMap F K (evaluate (2^s) n H w (D.tuple j) x) := by
  choose p hp cp using summand D H j x
  unfold residue sectionAt evaluate
  rw [map_sum]
  simp_rw [hp]
  rw [←map_sum]
  change (((∑ a,p a : PowerSeries K) : LaurentSeries K).coeff (0:ℕ))=_
  rw [LaurentSeries.coeff_coe_powerSeries,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [map_sum,cp]

end
end Lax641446Proofs.TowerMatrixValues
