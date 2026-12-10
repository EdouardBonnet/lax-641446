import Lax641446.TowerStability
import Mathlib.Tactic

namespace Lax641446Proofs.TowerStability
open Module Polynomial Lax641446.TowerField Lax641446.TowerGlobalSpace Lax641446.TowerJets Lax641446.TowerStability
open Lax641446.TowerIntegral Lax641446.TowerLocalBasis Lax641446.TowerConjugation Lax641446.TowerAmbient
open scoped Classical BigOperators TensorProduct
noncomputable section
variable {K : Type} [Field K]

private theorem integral_tensor {R O T U E F : Type} [Field R] [CommRing O] [Field T] [Field U] [Field E] [Field F]
    [srcT : Algebra R T] [dstT : Algebra R U] [srcE : Algebra R E] [dstE : Algebra R F]
    (σ : R →+* R) (τ : T →+* U) (g : E →+* F) (θ : O →+* O) (i : O →+* T) (j : O →+* U)
    (ht : τ.comp (algebraMap R T)=(algebraMap R U).comp σ)
    (hg : g.comp (algebraMap R E)=(algebraMap R F).comp σ) (hij : τ.comp i=j.comp θ)
    (t : T) (x : E) :
    ((algebraMap T (T ⊗[R] E)).comp i).IsIntegralElem (t • (1 ⊗ₜ[R] x)) →
    ((algebraMap U (U ⊗[R] F)).comp j).IsIntegralElem (τ t • (1 ⊗ₜ[R] g x)) := by
  let A := T ⊗[R] E
  let B := U ⊗[R] F
  let φ := Algebra.TensorProduct.mapRingHom σ τ g ht hg
  let l := algebraMap T A
  let m := algebraMap U B
  have left (y : T) : φ (l y)=m (τ y) := by
    change φ (y ⊗ₜ[R] (1:E))=τ y ⊗ₜ[R] 1
    simp only [φ,Algebra.TensorProduct.mapRingHom_tmul,map_one]
  have right (z : E) : φ (1 ⊗ₜ[R] z)=1 ⊗ₜ[R] g z := by simp [φ]
  have square : (m.comp j).comp θ=φ.comp (l.comp i) := by
    apply RingHom.ext; intro z
    exact (congrArg m (RingHom.congr_fun hij z).symm).trans (left (i z)).symm
  let := (l.comp i).toAlgebra
  let := (m.comp j).toAlgebra
  intro h
  have h' := IsIntegral.map_of_comp_eq θ φ square h
  change ((m.comp j).IsIntegralElem (φ (t • (1 ⊗ₜ[R] x)))) at h'
  have expr : φ (t • (1 ⊗ₜ[R] x))=τ t • (1 ⊗ₜ[R] g x) := by
    rw [Algebra.smul_def,Algebra.smul_def]
    change φ (l t*(1 ⊗ₜ[R] x))=m (τ t)*(1 ⊗ₜ[R] g x)
    rw [map_mul,left,right]
  exact expr ▸ h'

private theorem local_map (σ : K ≃+* K) {r n : ℕ} (L : Level K r n) (g : L.F →+* L.F)
    (coeff : ∀ c,g (algebraMap (RatFunc K) L.F c)=algebraMap (RatFunc K) L.F (rational σ c))
    (u : Option K) (d : ℕ) (x : L.F) (hx : regularAt L u d x) :
    regularAt L (u.map σ) d (g x) := by
  let T := LaurentSeries K
  let O := PowerSeries K
  let τ := laurent σ
  let J := incl K
  let t := J PowerSeries.X
  let src := (place K u).toAlgebra
  let dst := (place K (u.map σ)).toAlgebra
  have ht : τ.comp (place K u)=(place K (u.map σ)).comp (rational σ) :=
    RingHom.ext (Lax641446.TowerConjugation.charts σ u)
  have hpower (a : O) : τ (J a)=J (PowerSeries.map σ.toRingHom a) := (Lax641446.TowerConjugation.basic σ).2.2 a
  have same : τ (t^d)=t^d := by rw [map_pow,hpower,PowerSeries.map_X]
  have hh := integral_tensor (srcT:=src) (dstT:=dst) (rational σ) τ g (PowerSeries.map σ.toRingHom) J J
    ht (RingHom.ext coeff) (RingHom.ext hpower) (t^d) x hx
  rw [same] at hh
  exact hh

/--
---
conclusion: Lax641446.TowerStability.coordinate
---
A coefficient automorphism fixing the chosen base values fixes the
common denominator. On its numerator it acts coefficientwise.
-/
theorem coordinate (σ : K ≃+* K) (N : ℕ) (A : Finset K) (fixes : ∀ a∈A, σ a=a) (H : ℕ)
    (P : Numerators N A H) (i : Fin N) :
    Lax641446.TowerConjugation.rational σ (Lax641446.TowerAmbient.coordinates N A H P i)=
      Lax641446.TowerAmbient.coordinates N A H (twist σ P) i := by
  let a := algebraMap K (RatFunc K)
  let Xr := (RatFunc.X : RatFunc K)⁻¹
  let φ := rational σ
  have comm : φ.comp a=a.comp σ.toRingHom := RingHom.ext (Lax641446.TowerConjugation.basic σ).2.1
  have var : φ Xr=Xr := by rw [show Xr=RatFunc.X⁻¹ by rfl,map_inv₀,(Lax641446.TowerConjugation.basic σ).1]
  have eval (p : Polynomial K) : φ (p.eval₂ a Xr)=(p.map σ.toRingHom).eval₂ a Xr := by
    rw [Polynomial.hom_eval₂,comm,var,Polynomial.eval₂_map]
  have denom : (denominator A H).map σ.toRingHom=denominator A H := by
    change (Polynomial.mapRingHom σ.toRingHom) (∏ b∈A, (X-C b)^H)=_
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro b hb
    simp [fixes b hb]
  change φ ((P i : Polynomial K).eval₂ a Xr / (denominator A H).eval₂ a Xr)=_
  rw [map_div₀,eval,eval,denom]; rfl

private theorem mapped_value (σ : K ≃+* K) {r n : ℕ} (L : Level K r n) (g : L.F →+* L.F)
    (gc : ∀ c,g (algebraMap (RatFunc K) L.F c)=algebraMap (RatFunc K) L.F (rational σ c))
    (gb : ∀ i,g (L.basis i)=L.basis i)
    (A : Finset K) (fixes : ∀ a∈A, σ a=a) (H : ℕ) (P : Numerators (r^n) A H) :
    g (fieldValue L A H P)=fieldValue L A H (twist σ P) := by
  let x := fieldValue L A H P
  let y := fieldValue L A H (twist σ P)
  have orig (i) : L.basis.repr x i=coordinates _ A H P (numbering r n i) :=
    congrFun (L.basis.equivFun.apply_symm_apply _) i
  have image (i) : L.basis.repr y i=coordinates _ A H (twist σ P) (numbering r n i) :=
    congrFun (L.basis.equivFun.apply_symm_apply _) i
  change g x=y
  conv_lhs => rw [←L.basis.sum_repr x,map_sum]
  conv_rhs => rw [←L.basis.sum_repr y]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [Algebra.smul_def,Algebra.smul_def,map_mul,gc,gb,orig,image]; exact congrArg (fun z => algebraMap (RatFunc K) L.F z*L.basis i) (Lax641446.TowerStability.coordinate σ _ A fixes H P _))

/--
---
conclusion: Lax641446.TowerStability.invariant
---
Use the ring maps on both tensor factors to carry a monic integral
relation to the transformed local field, fixing the uniformizer. The
automorphism permutes the finite points and fixes infinity. On the
bounded numerator vectors the global map acts on polynomial coefficients
because the denominator and every tower monomial are fixed.
-/
theorem invariant (σ : K ≃+* K) {r n : ℕ} (L : Level K r n) (liftable : AllowsEvaluation L)
    (A : Finset K) (fixes : ∀ a∈A, σ a=a) (H d : ℕ) (P : Numerators (r^n) A H) :
    allowed L d (fieldValue L A H P) → allowed L d (fieldValue L A H (twist σ P)) := by
  obtain ⟨g,gc,_,gb⟩ := Lax641446.TowerConjugation.tower σ L liftable
  rw [←mapped_value σ L g gc gb A fixes H P]
  rintro ⟨finite,infinite⟩
  constructor
  · intro a
    obtain ⟨b,rfl⟩ := σ.surjective a
    exact local_map σ L g gc (some b) 0 _ (finite b)
  · exact local_map σ L g gc none d _ infinite

end
end Lax641446Proofs.TowerStability
