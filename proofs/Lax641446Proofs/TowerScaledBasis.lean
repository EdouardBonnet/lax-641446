import Lax641446.TowerScaledBasis
import Mathlib.Tactic

namespace Lax641446Proofs.TowerScaledBasis
open Matrix Module Lax641446.TowerLocalBasis Lax641446.TowerIntegral Lax641446.TowerCodimension
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K]

/--
---
conclusion: Lax641446.TowerScaledBasis.at_exponent
---
Use the given exponent to lift the scaled transition matrix to power
series. Its determinant gives the index. Cancel the parameter power
to recover the exact membership criterion for the unscaled element.
-/
theorem at_exponent {A : Type} [CommRing A] [Algebra (LaurentSeries K) A] (N δ h : ℕ)
    (b c : Basis (Fin N) (LaurentSeries K) A) (integral : integralBasis c)
    (nz : (b.toMatrix c).det≠0) (order : (b.toMatrix c).det.order=δ)
    (entries : ∀ i j, (incl K PowerSeries.X)^h*(b.toMatrix c) i j∈Set.range (incl K)) :
    ∃ f : LatticeMap K N, Function.Injective f ∧ f.det.order.toNat=N*h+δ ∧
      ∀ (x : A) (w : Fin N → PowerSeries K),
        (∀ i, incl K (w i)=(incl K PowerSeries.X)^h*b.repr x i) →
        (w∈LinearMap.range f ↔ regular (K:=K) x) := by
  let J := incl K
  let R := PowerSeries K
  let T := LaurentSeries K
  let t := J PowerSeries.X
  let M := b.toMatrix c
  have tnz : t≠0 := (map_ne_zero_iff J (IsFractionRing.injective R T)).mpr PowerSeries.X_ne_zero
  choose P hP using entries

  let B : Matrix (Fin N) (Fin N) R := P
  let f := B.mulVecLin
  have changed : B.map J=t^h • M := Matrix.ext (fun i j => hP i j)
  have eqMatrix : LinearMap.toMatrix (Pi.basisFun R (Fin N)) (Pi.basisFun R (Fin N)) f=B := by
    change (Matrix.toLin (Pi.basisFun R (Fin N)) (Pi.basisFun R (Fin N))).symm B.mulVecLin=B
    exact LinearMap.toMatrix'_toLin' B
  have Bnz : B.det≠0 := by
    have eq := congrArg Matrix.det changed
    have image : J B.det=(t^h • M).det := (J.map_det B).trans eq
    rw [Matrix.det_smul] at image
    intro z; rw [z,map_zero] at image; exact (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ tnz)) nz) image.symm
  refine ⟨f,Matrix.mulVec_injective_of_det_ne_zero Bnz,?_,?_⟩
  · exact Lax641446.TowerCodimension.scaled N h δ M nz order f (eqMatrix ▸ changed)
  intro x w hw
  have mapped (y : Fin N → R) (i : Fin N) : J (f y i)=t^h*(M *ᵥ (J ∘ y)) i := by
    change J (∑ j,B i j*y j)=t^h*∑ j,M i j*J (y j)
    simp only [map_sum,map_mul,Finset.mul_sum,←mul_assoc]
    exact Finset.sum_congr rfl (fun j _ => congrArg (·*J (y j)) (hP i j))
  have same : M *ᵥ c.repr x=b.repr x := c.toMatrix_mulVec_repr b x
  rw [integral]
  constructor
  · rintro ⟨y,hy⟩
    have eq : M *ᵥ (J ∘ y)=M *ᵥ c.repr x := by
      rw [same]; funext i; apply mul_left_cancel₀ (pow_ne_zero h tnz)
      rw [←mapped,hy,hw]
    have eq' := Matrix.mulVec_injective_of_det_ne_zero nz eq
    exact fun i => ⟨y i,congrFun eq' i⟩
  · intro hx
    choose y hy using hx
    refine ⟨y,?_⟩
    funext i; apply IsFractionRing.injective R T
    change J (f y i)=J (w i)
    rw [mapped,hw,show J ∘ y=c.repr x from funext hy,same]


/--
---
conclusion: Lax641446.TowerScaledBasis.construct
---
Clear the negative orders of every transition coefficient at once.
The scaled matrix over the power series ring represents an injective map
because its Laurent determinant is nonzero. Cancel the common parameter
power and use uniqueness of both sets of basis coordinates for the range
criterion. The determinant index formula supplies its exact codimension.
-/
theorem construct {A : Type} [CommRing A] [Algebra (LaurentSeries K) A] (N δ : ℕ)
    (b c : Basis (Fin N) (LaurentSeries K) A) (integral : integralBasis c)
    (nz : (b.toMatrix c).det≠0) (order : (b.toMatrix c).det.order=δ) :
    ∃ h₀ : ℕ, ∀ h≥h₀, ∃ f : LatticeMap K N, Function.Injective f ∧ f.det.order.toNat=N*h+δ ∧
      ∀ (x : A) (w : Fin N → PowerSeries K),
        (∀ i, incl K (w i)=(incl K PowerSeries.X)^h*b.repr x i) →
        (w∈LinearMap.range f ↔ regular (K:=K) x) := by
  let J := incl K
  let R := PowerSeries K
  let T := LaurentSeries K
  let t := J PowerSeries.X
  let M := b.toMatrix c
  have tnz : t≠0 := (map_ne_zero_iff J (IsFractionRing.injective R T)).mpr PowerSeries.X_ne_zero
  have to1 : t.order=1 := Lax641446.TowerNorm.regular _ 1 PowerSeries.order_X
  let pole (u : Fin N × Fin N) := (-(M u.1 u.2).order).toNat
  refine ⟨Finset.univ.sup pole,fun h bound => ?_⟩
  have entry (i j : Fin N) : t^h*M i j∈Set.range J := by
    apply (Lax641446.TowerIntegralCriterion.nonnegative _).mpr
    by_cases zero : M i j=0
    · simp [zero]
    have le : pole (i,j)≤h := (Finset.le_sup (f:=pole) (Finset.mem_univ (i,j))).trans bound
    dsimp only [pole] at le
    rw [HahnSeries.order_mul (pow_ne_zero h tnz) zero,HahnSeries.order_pow,to1,nsmul_eq_mul,mul_one]
    omega
  exact Lax641446.TowerScaledBasis.at_exponent N δ h b c integral nz order entry

end
end Lax641446Proofs.TowerScaledBasis
