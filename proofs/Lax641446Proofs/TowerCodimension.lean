import Lax641446.TowerCodimension
import Mathlib.Tactic

namespace Lax641446Proofs.TowerCodimension
open Lax641446.TowerIntegral Lax641446.TowerCodimension Matrix Module
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K]

/--
---
conclusion: Lax641446.TowerCodimension.count
---
In the sum of the discriminant order and twice the branch count, the
two ramification contributions cancel at every extension.
-/
theorem count (r : ℕ) (n B d R : ℕ → ℕ) (n0 : n 0=1) (B0 : B 0=1) (d0 : d 0=0)
    (degree : ∀ j, n (j+1)=r*n j)
    (branches : ∀ j, B (j+1)+(r-1)*R j=r*B j)
    (discr : ∀ j, d (j+1)=r*d j+2*(r-1)*R j) :
    ∀ j, d j+2*B j=2*n j := by
  intro j; induction j with
  | zero => rw [n0,B0,d0]
  | succ j ih =>
    calc d (j+1)+2*B (j+1) = r*d j+2*(B (j+1)+(r-1)*R j) := by rw [discr]; ring
         _ = r*(d j+2*B j) := by rw [branches]; ring
         _ = 2*n (j+1) := by rw [ih,degree]; ring

/--
---
conclusion: Lax641446.TowerCodimension.determinant
---
The trace determinant changes by the square of the coefficient
determinant. Its base order is twice the difference between the degree
and the number of local factors.
-/
theorem determinant {S : Type} [CommRing S] [Algebra (LaurentSeries K) S]
    (N B : ℕ) (b : Fin N → S) (M : Matrix (Fin N) (Fin N) (LaurentSeries K))
    (power : Algebra.discr (LaurentSeries K) b=1)
    (localOrder : (Algebra.discr (LaurentSeries K) (b ᵥ* M.map (algebraMap (LaurentSeries K) S))).order+2*B=2*N) :
    M.det.order=(N:ℤ)-B := by
  rw [Algebra.discr_of_matrix_vecMul,power,mul_one,HahnSeries.order_pow,nsmul_eq_mul] at localOrder
  omega

/--
---
conclusion: Lax641446.TowerCodimension.scaled
---
Scaling all coefficient rows by the h-th parameter power adds Nh to
the determinant order. Passing from power to Laurent series preserves
the order of the resulting nonzero determinant.
-/
theorem scaled (N h δ : ℕ) (M : Matrix (Fin N) (Fin N) (LaurentSeries K)) (nz : M.det≠0) (ord : M.det.order=δ)
    (f : LatticeMap K N)
    (changed : (LinearMap.toMatrix (Pi.basisFun (PowerSeries K) (Fin N)) (Pi.basisFun (PowerSeries K) (Fin N)) f).map (incl K)
      =(incl K PowerSeries.X)^h • M) : f.det.order.toNat=N*h+δ := by
  let t := incl K PowerSeries.X
  have tnz : t≠0 := (map_ne_zero_iff (incl K) (IsFractionRing.injective (PowerSeries K) (LaurentSeries K))).mpr PowerSeries.X_ne_zero
  have torder : t.order=1 := Lax641446.TowerNorm.regular PowerSeries.X 1 PowerSeries.order_X
  have det := congrArg Matrix.det changed
  rw [Matrix.det_smul,Fintype.card_fin,←pow_mul] at det
  have image : incl K f.det=t^(h*N)*M.det := by
    rw [←LinearMap.det_toMatrix (Pi.basisFun (PowerSeries K) (Fin N))]
    exact ((incl K).map_det _).trans det
  have fnz : f.det≠0 := by intro hf; rw [hf,map_zero] at image; exact (mul_ne_zero (pow_ne_zero _ tnz) nz) image.symm
  have lift := Lax641446.TowerNorm.regular f.det f.det.order.toNat (ENat.natCast_toNat_eq_self.mpr (PowerSeries.order_eq_top.not.mpr fnz)).symm
  rw [image,HahnSeries.order_mul (pow_ne_zero _ tnz) nz,HahnSeries.order_pow,torder,nsmul_eq_mul,mul_one,ord] at lift
  exact_mod_cast (by simpa only [Nat.mul_comm h N] using lift.symm : (f.det.order.toNat : ℤ)=(N*h:ℕ)+δ)

private theorem quotient_finite (N : ℕ) (f : LatticeMap K N) (inj : Function.Injective f) :
    Module.Finite K ((Fin N → PowerSeries K) ⧸ LinearMap.range f) := by
  let R := PowerSeries K
  let M := Fin N → R
  let b := Pi.basisFun R (Fin N)
  let P := LinearMap.range f
  have same : Module.finrank R P=Module.finrank R M := (LinearEquiv.ofInjective f inj).symm.finrank_eq
  let a := P.smithNormalFormCoeffs b same
  have inner (i : Fin N) : Module.Finite K (R ⧸ Ideal.span {a i}) := by
    let e := (Lax641446.TowerIndex.quotient (a i) (P.smithNormalFormCoeffs_ne_zero b same i)).some
    exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  let e := (P.quotientEquivPiSpan b same).restrictScalars K
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

/--
---
conclusion: Lax641446.TowerCodimension.dimension
---
Compose all the jet maps with the quotients by the scaled local
lattices. Their product has the sum of the local determinant orders as
its dimension. Rank-nullity bounds the kernel without requiring that
different places admit independent jet prescriptions.
-/
theorem dimension {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (N r H : ℕ) (room : r+1≤H) (ambient : Module.finrank K V=N*(1+(r+1)*H))
    (f : Fin (r+1) → LatticeMap K N) (inj : ∀ i, Function.Injective (f i))
    (jets : Fin (r+1) → V →ₗ[K] (Fin N → PowerSeries K))
    (δ : Fin (r+1) → ℕ) (bound : ∀ i, δ i≤N)
    (indices : ∀ i, (f i).det.order.toNat=N*(if i=Fin.last r then H-(r+1) else H)+δ i) :
    N≤Module.finrank K (permitted f jets) := by
  let R := PowerSeries K
  let M := Fin N → R
  let I := Fin (r+1)
  let P (i : I) := LinearMap.range (f i)
  let Q (i : I) := M ⧸ P i
  have finite (i : I) : Module.Finite K (Q i) := quotient_finite N (f i) (inj i)
  let q (i : I) : V →ₗ[K] Q i := ((P i).mkQ.restrictScalars K).comp (jets i)
  let T := LinearMap.pi q
  have ker : permitted f jets=LinearMap.ker T := by
    ext x
    simp only [permitted,Submodule.mem_iInf,Submodule.mem_comap,Submodule.restrictScalars_mem,LinearMap.mem_ker]
    change (∀ i, jets i x∈P i) ↔ T x=0
    constructor
    · intro h; funext i; exact (Submodule.Quotient.mk_eq_zero _).mpr (h i)
    · intro h i; exact (Submodule.Quotient.mk_eq_zero _).mp (congrFun h i)
  have dims (i : I) : Module.finrank K (Q i)=(f i).det.order.toNat := Lax641446.TowerIndex.index N (f i) (inj i)
  have sum : Module.finrank K (∀ i, Q i)=r*(N*H)+N*(H-(r+1))+∑ i,δ i := by
    rw [Module.finrank_pi_fintype]; simp only [dims,indices,Finset.sum_add_distrib]
    congr 1; rw [Fin.sum_univ_castSucc]; simp [Fin.castSucc_ne_last]
  have dBound : ∑ i, δ i≤(r+1)*N := (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)).trans_eq (by simp)
  have rank := T.finrank_range_add_finrank_ker
  have upper := (LinearMap.range T).finrank_le
  rw [sum] at upper
  rw [ambient] at rank
  rw [ker]
  nlinarith [congrArg (fun u => N*u) (Nat.sub_add_cancel room)]

end
end Lax641446Proofs.TowerCodimension
