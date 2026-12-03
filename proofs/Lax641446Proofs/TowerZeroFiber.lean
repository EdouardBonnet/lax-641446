import Lax641446.TowerZeroFiber
import Mathlib.Tactic

namespace Lax641446Proofs.TowerZeroFiber
open Lax641446.TowerField Lax641446.TowerIntegral Lax641446.TowerParameter Lax641446.TowerBranchData
open scoped BigOperators Classical TensorProduct
noncomputable section
variable {K : Type} [Field K]

private theorem order_product {I : Type} [Fintype I] (a : I → LaurentSeries K) (nz : ∀ i,a i≠0) :
    (∏ i,a i).order=∑ i,(a i).order := by
  have claim (S : Finset I) : (∏ i∈S,a i).order=∑ i∈S,(a i).order := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,
        HahnSeries.order_mul (nz i) (Finset.prod_ne_zero_iff.mpr (fun j _ => nz j)),ih]
  exact claim Finset.univ

/--
---
conclusion: Lax641446.TowerZeroFiber.discriminant
---
The discriminant of a product integral basis is the product of
the individual discriminants, each nonzero. Adding their orders
gives twice the total degree minus twice the number of factors.
-/
theorem discriminant {r n : ℕ} {x : LaurentSeries K} (D : Data K r n x) :
    (Algebra.discr (LaurentSeries K) (Pi.basis D.basis)).order=2*((r:ℤ)^n-Fintype.card D.I) := by
  rw [Lax641446.TowerProduct.discriminant,order_product _ D.discr_ne]
  simp only [D.disc,←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one]
  have degree : (∑ i : D.I,(Fintype.card (D.J i):ℤ))=(r:ℤ)^n := by exact_mod_cast D.degree
  rw [degree]

set_option maxHeartbeats 700000 in
private theorem realize {r n : ℕ} (L : Level K r n) (liftable : AllowsEvaluation L)
    (v : RatFunc K →+* LaurentSeries K) (D : Data K r n (v RatFunc.X⁻¹)) :
    letI := v.toAlgebra
    ∃ e : LaurentSeries K ⊗[RatFunc K] L.F ≃ₐ[LaurentSeries K] (∀ i,D.E i),
      (∀ i j, e (1 ⊗ₜ[RatFunc K] L.x j) i=D.y i j) ∧
      ∀ f : L.F, v (Algebra.norm (RatFunc K) f)=∏ i,Algebra.norm (LaurentSeries K) (e (1 ⊗ₜ[RatFunc K] f) i) := by
  let F := LaurentSeries K
  let _ := v.toAlgebra
  let vb (i : D.I) := (algebraMap F (D.E i)).comp v
  let alg (i : D.I) : Algebra (RatFunc K) (D.E i) := (vb i).toAlgebra
  let tower (i : D.I) : IsScalarTower (RatFunc K) F (D.E i) := IsScalarTower.of_algebraMap_eq' rfl
  choose φ base hx using fun i => liftable (D.E i) (vb i) (D.y i) (D.initial i) (D.steps i)
  let ψ (i : D.I) : L.F →ₐ[RatFunc K] D.E i := {φ i with commutes' := base i}
  let e (i : D.I) := (ψ i).liftEquiv (RatFunc K) F L.F (D.E i)
  let G := AlgHom.pi e
  have pure (i : D.I) (f : L.F) : e i (1 ⊗ₜ[RatFunc K] f)=φ i f := by simp [e,ψ]
  have pair (i j : D.I) : ∃ h : F ⊗[RatFunc K] L.F, e i h=1 ∧ (j≠i → e j h=0) := by
    by_cases same : j=i
    · exact ⟨1,map_one _,fun ne => (ne same).elim⟩
    obtain ⟨l,a,b,ne,hi,hj⟩ := D.separate i j (Ne.symm same)
    let z : F ⊗[RatFunc K] L.F := 1 ⊗ₜ[RatFunc K] L.x l-algebraMap F _ b
    have zi : e i z=algebraMap F (D.E i) (a-b) := by
      dsimp only [z]
      rw [map_sub (e i),pure,hx,hi,(e i).commutes]
      exact (map_sub (algebraMap F (D.E i)) a b).symm
    have zj : e j z=0 := by
      dsimp only [z]
      rw [map_sub (e j),pure,hx,hj,(e j).commutes]
      exact sub_self _
    refine ⟨(a-b)⁻¹ • z,?_,fun _ => ?_⟩
    · rw [map_smul,Algebra.smul_def,zi,←map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr ne),map_one]
    · rw [map_smul,zj,smul_zero]
  choose w hit miss using pair
  let mask (i : D.I) := ∏ j,w i j
  have idemp (i k : D.I) : e k (mask i)=if i=k then 1 else 0 := by
    rw [show e k (mask i)=∏ j,e k (w i j) from map_prod ..]
    split_ifs with hi
    · subst k; simp [hit]
    · exact Finset.prod_eq_zero (Finset.mem_univ k) (miss i k (Ne.symm hi))
  have pre (i : D.I) (j : D.J i) : ∃ f : L.F, φ i f=D.basis i j := by
    obtain ⟨a,ha⟩ := D.monomials i j
    exact ⟨∏ l : Fin n,(L.x l.castSucc)⁻¹^(a l),by simp only [map_prod,map_pow,map_inv₀,hx,ha]⟩
  choose f hf using pre
  have onto : Function.Surjective G := by
    intro y
    let term (i : D.I) := mask i * ∑ j : D.J i,(D.basis i).repr (y i) j • (1 ⊗ₜ[RatFunc K] f i j)
    refine ⟨∑ i,term i,funext fun k => ?_⟩
    change e k (∑ i,term i)=y k
    rw [map_sum,Finset.sum_eq_single k]
    · simp only [term,map_mul,idemp,if_true,one_mul,map_sum,map_smul,pure,hf,(D.basis k).sum_repr]
    · intro i _ hi; simp only [term,map_mul,idemp,if_neg hi,zero_mul]
    · simp
  let : Module.Finite F (∀ i,D.E i) := Module.Finite.of_basis (Pi.basis D.basis)
  let : Module.Finite F (F ⊗[RatFunc K] L.F) := Module.Finite.of_basis (L.basis.baseChange F)
  have dim : Module.finrank F (F ⊗[RatFunc K] L.F)=Module.finrank F (∀ i,D.E i) := by
    rw [Module.finrank_eq_card_basis (L.basis.baseChange F),Module.finrank_eq_card_basis (Pi.basis D.basis),Fintype.card_sigma,D.degree]
    simp
  have inj : Function.Injective G := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=G.toLinearMap) dim).mpr onto
  let H := AlgEquiv.ofBijective G ⟨inj,onto⟩
  refine ⟨H,fun i j => (pure i (L.x j)).trans (hx i j),fun f => ?_⟩
  let : Module.Finite (RatFunc K) L.F := Module.Finite.of_basis L.basis
  exact (Lax641446.TowerFiber.norm (R:=RatFunc K) (T:=F) f).symm.trans
    ((Algebra.norm_eq_of_algEquiv H _).symm.trans ((Lax641446.TowerProduct.operations D.basis _).2))

/--
---
conclusion: Lax641446.TowerZeroFiber.identify
---
At the zero chart the explicit splitting tree gives the full list of
candidate branch fields. Distinct branches differ at an earlier root
already in the base field. Normalizing that coordinate and multiplying
over the other branches yields every coordinate idempotent. The
global monomials in the reciprocal generators generate every integral
basis independently inside the product. Equality of dimensions gives
the claimed power-series and norm calculations on the full fiber.
-/
theorem identify [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) :
    let v := chart K 0
    letI := v.toAlgebra
    ∃ (D : Data K (2^s) n (v RatFunc.X⁻¹))
      (e : LaurentSeries K ⊗[RatFunc K] L.F ≃ₐ[LaurentSeries K] (∀ i,D.E i)),
      (∀ i j, e (1 ⊗ₜ[RatFunc K] L.x j) i=D.y i j) ∧
      (∀ f : L.F, v (Algebra.norm (RatFunc K) f)=∏ i,Algebra.norm (LaurentSeries K) (e (1 ⊗ₜ[RatFunc K] f) i)) ∧
      (Algebra.discr (LaurentSeries K) (Pi.basis D.basis)).order=2*(((2^s:ℕ):ℤ)^n-Fintype.card D.I) := by
  let v := chart K 0
  have val : v RatFunc.X⁻¹=incl K PowerSeries.X := by
    simpa only [map_zero,zero_add] using (Lax641446.TowerParameter.expansions K 0 0).1
  have build : Nonempty (Lax641446.TowerZeroBranches.Branches K (2^s) n (v RatFunc.X⁻¹)) := by
    rw [val]; exact Lax641446.TowerZeroBranches.at_zero s positive n
  obtain ⟨tree⟩ := build
  obtain ⟨D⟩ := Lax641446.TowerBranchData.construct s positive tree
  obtain ⟨e,vals,norms⟩ := realize L liftable v D
  exact ⟨D,e,vals,norms,Lax641446.TowerZeroFiber.discriminant D⟩

end
end Lax641446Proofs.TowerZeroFiber
