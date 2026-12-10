import Lax641446.TowerZeroCount
import Mathlib.Tactic

namespace Lax641446Proofs.TowerZeroCount
open Module Polynomial Lax641446.TowerField Lax641446.TowerGoodFiber Lax641446.TowerRationalFiber
open Lax641446.TowerParameter Lax641446.TowerIntegral Lax641446.TowerGlobalSpace Lax641446.TowerGlobalNorm
open Lax641446.TowerNormPolynomial Lax641446.TowerLocalBasis Lax641446.TowerJets Lax641446.TowerZeroCount
open scoped BigOperators Classical TensorProduct
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [CharP F 2] [Field k] [Algebra F k]

/--
---
conclusion: Lax641446.TowerZeroCount.construct
---
Pair a good base point with its successor choices in the split fiber.
The distinct residue tuples exhaust the rational tuples of the tower,
and the scalar charts identify their product with the global norm.
-/
theorem construct [CharP k 2] [IsAlgClosed k] (s : ℕ) (positive : 0<s) (size : Fintype.card F=(2^s)^2)
    (n : ℕ) (L : Level k (2^s) n) (liftable : AllowsEvaluation L) : Nonempty (Atlas F s n L) := by
  obtain ⟨w,z,v,inj,all,first,gen,coeff,prod⟩ := Lax641446.TowerRationalFiber.atlas s positive size n L liftable
  exact ⟨⟨fun j => v j.1 j.2,fun j => w j.1 j.2,inj,all,fun j => first j.1 j.2,
    fun j i => ⟨z j.1 j.2 i,gen j.1 j.2 i⟩,fun j => coeff j.1 j.2,prod⟩⟩

private theorem evaluate_integral {O R T E : Type} [CommRing O] [Field R] [Field T] [Field E]
    [Algebra R T] [Algebra R E] (J : O →+* T) (g : E →ₐ[R] T) (x : E)
    (h : ((algebraMap T (T ⊗[R] E)).comp J).IsIntegralElem (1 ⊗ₜ[R] x)) :
    J.IsIntegralElem (g x) := by
  let e : (T ⊗[R] E) →ₐ[T] T := Algebra.TensorProduct.lift (AlgHom.id T T) g (fun _ _ => Commute.all _ _)
  have comm : e.toRingHom.comp ((algebraMap T (T ⊗[R] E)).comp J)=J :=
    RingHom.ext (fun c => e.commutes _)
  have im := h.map e.toRingHom
  rw [comm] at im
  have value : e (1 ⊗ₜ[R] x)=g x := by
    change (Algebra.TensorProduct.lift (AlgHom.id T T) g _) (1 ⊗ₜ[R] x)=g x
    rw [Algebra.TensorProduct.lift_tmul]; exact one_mul _
  exact value ▸ im

set_option maxHeartbeats 600000 in
/--
---
conclusion: Lax641446.TowerZeroCount.regular
---
Each branch map factors through the tensor algebra at its base point.
It carries a monic integral relation over the base power series to a
monic relation in the Laurent field. The power series ring is
integrally closed there.
-/
theorem regular {s n : ℕ} {L : Level k (2^s) n} (D : Atlas F s n L) (d : ℕ) (x : L.F)
    (hx : allowed L d x) (j : Positions F s n) : D.branch j x∈Set.range (incl k) := by
  let T := LaurentSeries k
  let R := RatFunc k
  let O := PowerSeries k
  let J := incl k
  let a := algebraMap F k j.1.val
  let v := chart k a
  let := v.toAlgebra
  let S := T ⊗[R] L.F
  let g : L.F →ₐ[R] T := ⟨D.branch j,D.scalars j⟩
  have integral : ((algebraMap T S).comp J).IsIntegralElem (1 ⊗ₜ[R] x) := by
    have h := hx.1 a
    change ((algebraMap T S).comp J).IsIntegralElem ((J PowerSeries.X)^0 • (1 ⊗ₜ[R] x : S)) at h
    simpa only [pow_zero,one_smul] using h
  have at_j : IsIntegral O (D.branch j x) := evaluate_integral J g x integral
  exact (IsIntegrallyClosed.isIntegral_iff (R:=O) (K:=T)).mp at_j

private theorem multiplicities {A P : Type} [Fintype A] [Fintype P]
    (p : Polynomial k) (nz : p≠0) (a : A → k) (inj : Function.Injective a)
    (z : A → P → PowerSeries k) (norm : ∀ i,translate (a i) p=∏ j,z i j) :
    (Finset.univ.filter (fun u : A × P => (z u.1 u.2).constantCoeff=0)).card≤p.natDegree := by
  let e := Fintype.equivFin P
  have localBound (i : A) : (Finset.univ.filter (fun j => (z i j).constantCoeff=0)).card≤p.rootMultiplicity (a i) := by
    let y (j : Fin (Fintype.card P)) := z i (e.symm j)
    have h := Lax641446.TowerNormPolynomial.multiplicity p nz (a i) _ y
      ((norm i).trans (Fintype.prod_equiv e _ _ (fun j => by simp [y])))
    apply le_trans _ h
    apply le_of_eq
    simp only [Finset.card_filter]
    exact Fintype.sum_equiv e _ _ (fun j => by simp [y])
  let U := Finset.univ.image a
  have total : ∑ i,p.rootMultiplicity (a i)≤p.roots.card := by
    simp only [←Polynomial.count_roots]
    calc ∑ i,p.roots.count (a i) = ∑ b∈U,p.roots.count b := (Finset.sum_image (s:=Finset.univ) (g:=a) (f:=fun b => p.roots.count b) (fun _ _ _ _ h => inj h)).symm
         _ ≤ ∑ b∈U∪p.roots.toFinset,p.roots.count b := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (by intros; omega)
         _ = p.roots.card := Multiset.sum_count_eq_card (by intro b hb; exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hb))
  calc _ = ∑ i,(Finset.univ.filter (fun j => (z i j).constantCoeff=0)).card := by
         simp only [Finset.card_filter,Fintype.sum_prod_type]
       _ ≤ _ := (Finset.sum_le_sum (fun i _ => localBound i)).trans (total.trans p.card_roots')

/--
---
conclusion: Lax641446.TowerZeroCount.zeros
---
At each good rational base value the polynomial norm is the product
of all branch expansions. After applying the local multiplicity bound,
sum over distinct base values. Their total root multiplicity is at most
the degree of the polynomial norm.
-/
theorem zeros [CharP k 2] [IsAlgClosed k] (s : ℕ) (positive : 0<s) (n : ℕ) (L : Level k (2^s) n)
    (liftable : AllowsEvaluation L) (D : Atlas F s n L) (d : ℕ) (x : L.F) (nz : x≠0) (hx : allowed L d x) :
    (Finset.univ.filter (fun j => residue D x j=0)).card≤d*((2^s)^n) := by
  obtain ⟨p,pnz,degree,eq⟩ := Lax641446.TowerGlobalNorm.polynomial s positive n L liftable d x nz hx
  choose z hz using Lax641446.TowerZeroCount.regular D d x hx
  let a (b : Bases F s) := algebraMap F k b.val
  have inj : Function.Injective a := (algebraMap F k).injective.comp Subtype.val_injective
  have product (b : Bases F s) : translate (a b) p=∏ j,z (b,j) := by
    apply IsFractionRing.injective (PowerSeries k) (LaurentSeries k)
    change incl k _=incl k _
    rw [map_prod]
    have eval : finitePoint (a b) (physical L x)=incl k (translate (a b) p) := by
      rw [eq]; exact IsFractionRing.lift_algebraMap _ p
    rw [←eval,D.product]
    exact Finset.prod_congr rfl (fun j _ => (hz (b,j)).symm)
  have res (j : Positions F s n) : residue D x j=(z j).constantCoeff := by
    change (D.branch j x).coeff 0=_
    rw [←hz j]
    change ((z j : PowerSeries k):LaurentSeries k).coeff (0:ℕ)=_
    rw [LaurentSeries.coeff_coe_powerSeries,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [res]
  exact (multiplicities p pnz a inj (fun b j => z (b,j)) product).trans degree

end
end Lax641446Proofs.TowerZeroCount
