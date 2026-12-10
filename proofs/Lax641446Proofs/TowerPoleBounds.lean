import Lax641446.TowerPoleBounds
import Mathlib.Tactic

namespace Lax641446Proofs.TowerPoleBounds
open Module Polynomial Lax641446.TowerField Lax641446.TowerGlobalSpace Lax641446.TowerJets
open Lax641446.TowerLocalBasis Lax641446.TowerIntegral Lax641446.TowerParameter Lax641446.TowerPoleBounds
open scoped Classical TensorProduct
noncomputable section
variable {K : Type} [Field K] {r n : ℕ}

private theorem local_arithmetic (L : Level K r n) (u : Option K) :
    (∀ d c, regularAt L u d (scalar L c)) ∧
    (∀ d x y, regularAt L u d x → regularAt L u d y → regularAt L u d (x+y)) ∧
    ∀ d e x y, regularAt L u d x → regularAt L u e y → regularAt L u (d+e) (x*y) := by
  let T := LaurentSeries K
  let O := PowerSeries K
  let v := place K u
  let := v.toAlgebra
  let S := T ⊗[RatFunc K] L.F
  let j : L.F →+* S := Algebra.TensorProduct.includeRight.toRingHom
  let t : T := incl K PowerSeries.X
  let m := algebraMap T S
  let b := m.comp (incl K)
  let := b.toAlgebra
  have form (d) (x : L.F) : localValue L u d x=m (t^d)*j x :=
    Algebra.smul_def (t^d) (1 ⊗ₜ[RatFunc K] x : S)
  have at_base (a : RatFunc K) : j (algebraMap (RatFunc K) L.F a)=m (v a) := by
    change 1 ⊗ₜ[RatFunc K] (algebraMap (RatFunc K) L.F a)=(v a) ⊗ₜ[RatFunc K] (1:L.F)
    change 1 ⊗ₜ[RatFunc K] (algebraMap (RatFunc K) L.F a)=(algebraMap (RatFunc K) T a) ⊗ₜ[RatFunc K] (1:L.F)
    have eq := TensorProduct.smul_tmul (R:=RatFunc K) a (1:T) (1:L.F)
    simpa only [Algebra.smul_def,mul_one] using eq.symm
  refine ⟨?_,?_,?_⟩
  · intro d c
    have val : localValue L u d (scalar L c)=b (PowerSeries.X^d*PowerSeries.C c) := by
      rw [form,show scalar L c=algebraMap (RatFunc K) L.F (algebraMap K (RatFunc K) c) by rfl,at_base,Lax641446.TowerLocalBasis.constants u,←map_mul]
      simp only [b,RingHom.comp_apply,map_mul,map_pow,t]
    change b.IsIntegralElem _
    rw [val]; exact b.isIntegralElem_map
  · intro d x y hx hy
    have eq : localValue L u d (x+y)=localValue L u d x+localValue L u d y := by
      rw [form,form,form,map_add,mul_add]
    change IsIntegral O (localValue L u d (x+y))
    rw [eq]; exact (show IsIntegral O (localValue L u d x) from hx).add hy
  · intro d e x y hx hy
    have eq : localValue L u (d+e) (x*y)=localValue L u d x*localValue L u e y := by
      rw [form,form,form,pow_add,map_mul,map_mul]; ring
    change IsIntegral O (localValue L u (d+e) (x*y))
    rw [eq]; exact (show IsIntegral O (localValue L u d x) from hx).mul hy

/--
---
conclusion: Lax641446.TowerPoleBounds.arithmetic
---
In each tensor algebra the local value is the image of the function
times the chosen scalar power. For constants this is itself an integral
scalar. Addition distributes over a fixed scalar power and multiplication
adds the exponents. Integral elements are closed under both operations.
-/
theorem arithmetic (L : Level K r n) :
    (∀ (d : ℕ) (c : K), allowed L d (scalar L c)) ∧
    (∀ (d : ℕ) (x y : L.F), allowed L d x → allowed L d y → allowed L d (x+y)) ∧
    ∀ (d e : ℕ) (x y : L.F), allowed L d x → allowed L e y → allowed L (d+e) (x*y) := by
  refine ⟨fun d c => ⟨fun a => (local_arithmetic L (some a)).1 0 c,(local_arithmetic L none).1 d c⟩,?_,?_⟩
  · exact fun d x y hx hy => ⟨fun a => (local_arithmetic L (some a)).2.1 0 x y (hx.1 a) (hy.1 a),(local_arithmetic L none).2.1 d x y hx.2 hy.2⟩
  · exact fun d e x y hx hy => ⟨fun a => (local_arithmetic L (some a)).2.2 0 0 x y (hx.1 a) (hy.1 a),(local_arithmetic L none).2.2 d e x y hx.2 hy.2⟩

end
end Lax641446Proofs.TowerPoleBounds
