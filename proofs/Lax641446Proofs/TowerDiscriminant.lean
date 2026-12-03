import Lax641446.TowerDiscriminant
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.Tactic

namespace Lax641446Proofs.TowerDiscriminant
open Polynomial Lax641446.TowerPole Lax641446.TowerDiscriminant
noncomputable section
variable {K : Type} [Field K]

/--
---
conclusion: Lax641446.TowerDiscriminant.trace
---
The reciprocal polynomial is Eisenstein. Its derivative at the root w
is a times w to the r minus 2. The norm of w is a, and the norm of the
base scalar a is a to the r. The norm formula for the trace determinant
therefore gives a to the 2(r-1), whose order follows by multiplicativity.
-/
theorem trace [CharP K 2] (a : PowerSeries K) (order : a.order=1) (s : ℕ) (positive : 0<s) :
    let r := 2^s
    ∃ δ : PowerSeries K, δ.order=2*(r-1 : ℕ) ∧
      Algebra.discr (LaurentSeries K) (fun i : Fin r => (AdjoinRoot.root (localPolynomial a r))^(i:ℕ)) =
        algebraMap (PowerSeries K) (LaurentSeries K) δ := by
  let r := 2^s
  let F := LaurentSeries K
  let t : F := algebraMap (PowerSeries K) F a
  let p := localPolynomial a r
  have : CharP (PowerSeries K) 2 := charP_of_injective_ringHom (f:=PowerSeries.C) PowerSeries.C_injective 2
  have : CharP (LaurentSeries K) 2 := IsFractionRing.charP_of_isFractionRing (PowerSeries K) 2
  have large : 1<r := one_lt_pow₀ (by decide) positive.ne'
  obtain ⟨hmonic,hdeg,irr⟩ := Lax641446.TowerPole.reciprocal_data a order r large
  have monic : p.Monic := hmonic.map _
  have degree : p.natDegree=r := (hmonic.natDegree_map _).trans hdeg
  have : Fact (Irreducible p) := ⟨irr⟩
  let E := AdjoinRoot p
  let pb := AdjoinRoot.powerBasis monic.ne_zero
  have : Module.Finite F (AdjoinRoot p) := pb.finite
  have minimal : minpoly F pb.gen=p := AdjoinRoot.minpoly_powerBasis_gen_of_monic monic
  have dim : pb.dim=r := degree
  have finrank : Module.finrank F (AdjoinRoot p)=r := pb.finrank.trans dim
  have cast : (r:F)=0 := by change ((2^s:ℕ) : LaurentSeries K)=0; rw [Nat.cast_pow,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_pow positive.ne']
  have odd : ((r-1:ℕ):F)=1 := by rw [Nat.cast_sub (by omega),Nat.cast_one,cast,zero_sub,CharTwo.neg_eq]
  have expr : p=X^r-(C t*X^(r-1)+C t) := by simp [p,localPolynomial,reciprocal,t,F]
  have diff : p.derivative=C t * X^(r-2) := by
    rw [expr]; simp [derivative_X_pow,cast,odd,CharTwo.neg_eq,show r-1-1=r-2 by omega]
  have tnz : t≠0 := by
    intro e
    have az : a=0 := IsFractionRing.injective (PowerSeries K) F (e.trans (map_zero _).symm)
    simp [az] at order
  have sep : IsSeparable F pb.gen := by
    rw [IsSeparable,minimal,separable_iff_derivative_ne_zero irr,diff]
    exact mul_ne_zero (C_ne_zero.mpr tnz) (pow_ne_zero _ X_ne_zero)
  have : Algebra.IsSeparable F E := (AlgEquiv.Algebra.isSeparable_iff pb.equivAdjoinSimple).mp
    ((IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F E).mpr sep)
  have coeff : p.coeff 0=t := by simp [expr,coeff_X_pow,show 0≠r by omega,show 0≠r-1 by omega,CharTwo.neg_eq]
  have rootnorm : Algebra.norm F pb.gen=t := by rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb,minimal,coeff,CharTwo.neg_eq,one_pow,one_mul]
  let δ := a^(2*(r-1))
  refine ⟨δ,?_,?_⟩
  · change (a^(2*(r-1))).order=_; rw [PowerSeries.order_pow,order,nsmul_eq_mul,mul_one]; norm_cast
  have equality : (fun i : Fin r => (AdjoinRoot.root p)^(i:ℕ)) = pb.basis ∘ (finCongr dim).symm := by
    funext i; rw [Function.comp_apply,pb.basis_eq_pow]; rfl
  change Algebra.discr F (fun i : Fin r => (AdjoinRoot.root p)^(i:ℕ)) = _
  rw [equality,Algebra.discr_reindex,Algebra.discr_powerBasis_eq_norm F pb,minimal,diff,CharTwo.neg_eq,one_pow,one_mul]
  simp only [map_mul,map_pow,aeval_C,aeval_X,Algebra.norm_algebraMap,finrank,rootnorm]
  change t^r*t^(r-2)=algebraMap (PowerSeries K) F (a^(2*(r-1)))
  rw [← pow_add,map_pow,show r+(r-2)=2*(r-1) by omega]

end
end Lax641446Proofs.TowerDiscriminant
