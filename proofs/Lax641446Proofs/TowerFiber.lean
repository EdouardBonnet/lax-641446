import Lax641446.TowerFiber
import Mathlib.Tactic

namespace Lax641446Proofs.TowerFiber
open Lax641446.TowerFiber Polynomial TensorProduct
open scoped TensorProduct Classical
noncomputable section

/--
---
conclusion: Lax641446.TowerFiber.factors
---
Any list of polynomial representatives at the factors comes from one
polynomial over the product. Its class is zero if each projection is
divisible by the projected equation, since the quotient polynomials
also assemble into one polynomial over the product.
-/
theorem factors (T : Type) [CommRing T] {I : Type} [Finite I] (S : I → Type) [∀ i, CommRing (S i)]
    [∀ i, Algebra T (S i)] (p : Polynomial (∀ i, S i)) :
    ∃ e : AdjoinRoot p ≃ₐ[T] (∀ i, AdjoinRoot (component S p i)),
      (∀ i, e (AdjoinRoot.root p) i=AdjoinRoot.root (component S p i)) ∧
      ∀ (a : ∀ i, S i) i, e (AdjoinRoot.of p a) i=AdjoinRoot.of (component S p i) (a i) := by
  let q := component S p
  let E := Polynomial.piEquiv S
  let f (i : I) := AdjoinRoot.mapAlgHom (Pi.evalAlgHom T S i) p (q i) (dvd_refl _)
  let g := AlgHom.pi f
  have atMk (v : Polynomial (∀ i, S i)) (i : I) : g (AdjoinRoot.mk p v) i=AdjoinRoot.mk (q i) (E v i) := by
    induction v using Polynomial.induction_on' with
    | add a b ha hb =>
      change f i (AdjoinRoot.mk p (a+b))=_
      rw [map_add,map_add,show f i (AdjoinRoot.mk p a)=_ from ha,show f i (AdjoinRoot.mk p b)=_ from hb]
      simp only [map_add,Pi.add_apply]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial]
      change f i (AdjoinRoot.mk p (C a*X^n))=_
      simp only [map_mul,map_pow,Pi.mul_apply,Pi.pow_apply]
      change f i (AdjoinRoot.of p a)*(f i (AdjoinRoot.root p))^n =
        AdjoinRoot.mk (q i) ((C a).map (Pi.evalRingHom S i))*AdjoinRoot.mk (q i) (X.map (Pi.evalRingHom S i))^n
      rw [Polynomial.map_C,Polynomial.map_X]
      change AdjoinRoot.map (Pi.evalRingHom S i) p (q i) (dvd_refl _) (AdjoinRoot.of p a) *
        (AdjoinRoot.map (Pi.evalRingHom S i) p (q i) (dvd_refl _) (AdjoinRoot.root p))^n=_
      exact congrArg₂ (fun u v : AdjoinRoot (q i) => u*v^n)
        (AdjoinRoot.map_of (Pi.evalRingHom S i) p (q i) (dvd_refl _) a)
        (AdjoinRoot.map_root (Pi.evalRingHom S i) p (q i) (dvd_refl _))
  have inj : Function.Injective g := (injective_iff_map_eq_zero _).mpr (fun y h => by
    obtain ⟨v,rfl⟩ := AdjoinRoot.mk_surjective y
    apply AdjoinRoot.mk_eq_zero.mpr
    have div (i : I) : q i ∣ E v i := AdjoinRoot.mk_eq_zero.mp ((atMk v i).symm.trans (congrFun h i))
    choose w hw using div
    refine ⟨E.symm w,E.injective (funext fun i => ?_)⟩
    rw [map_mul,Pi.mul_apply,E.apply_symm_apply]; exact hw i)
  have onto : Function.Surjective g := by
    intro u
    choose a ha using fun i => AdjoinRoot.mk_surjective (u i)
    refine ⟨AdjoinRoot.mk p (E.symm a),funext (fun i => ?_)⟩
    rw [atMk,E.apply_symm_apply,ha]
  refine ⟨AlgEquiv.ofBijective g ⟨inj,onto⟩,fun i => ?_,fun a i => ?_⟩
  · exact AdjoinRoot.map_root (Pi.evalRingHom S i) p (q i) (dvd_refl _)
  · exact AdjoinRoot.map_of (Pi.evalRingHom S i) p (q i) (dvd_refl _) a

/--
---
conclusion: Lax641446.TowerFiber.extend
---
Base change commutes with the polynomial quotient. Transport the
coefficient ring through its given product decomposition and apply the
product quotient isomorphism. Both the generator and the coefficient
maps commute with this composite.
-/
theorem extend {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    {I : Type} [Finite I] (A : I → Type) [∀ i, CommRing (A i)] [∀ i, Algebra T (A i)]
    (base : T ⊗[R] S ≃ₐ[T] (∀ i, A i)) (p : Polynomial S) :
    let q := (p.map (Algebra.TensorProduct.includeRight (A:=T) (R:=R)).toRingHom).map base.toRingHom
    ∃ e : T ⊗[R] AdjoinRoot p ≃ₐ[T] (∀ i, AdjoinRoot (component A q i)),
      (∀ i, e (1 ⊗ₜ[R] AdjoinRoot.root p) i=AdjoinRoot.root (component A q i)) ∧
      ∀ (c : S) i, e (1 ⊗ₜ[R] AdjoinRoot.of p c) i=AdjoinRoot.of (component A q i) (base (1 ⊗ₜ[R] c) i) := by
  let p' := p.map (Algebra.TensorProduct.includeRight (A:=T) (R:=R)).toRingHom
  let q := p'.map base.toRingHom
  let h := AdjoinRoot.tensorAlgEquiv p p' rfl
  let j := AdjoinRoot.mapAlgEquiv base p' q (Associated.refl _)
  obtain ⟨k,kr,kc⟩ := Lax641446.TowerFiber.factors T A q
  refine ⟨(h.trans j).trans k,fun i => ?_,fun c i => ?_⟩
  · change k (j (h (1 ⊗ₜ[R] AdjoinRoot.root p))) i=_
    rw [show h (1 ⊗ₜ[R] AdjoinRoot.root p)=AdjoinRoot.root p' from AdjoinRoot.tensorAlgEquiv_root p p' rfl,show j (AdjoinRoot.root p')=AdjoinRoot.root q from AdjoinRoot.map_root base.toRingHom p' q (dvd_refl _)]; exact kr i
  · change k (j (h (1 ⊗ₜ[R] AdjoinRoot.of p c))) i=_
    rw [show h (1 ⊗ₜ[R] AdjoinRoot.of p c)=AdjoinRoot.of p' (1 ⊗ₜ[R] c) from AdjoinRoot.tensorAlgEquiv_of p p' rfl,show j (AdjoinRoot.of p' (1 ⊗ₜ[R] c))=AdjoinRoot.of q (base (1 ⊗ₜ[R] c)) from AdjoinRoot.map_of base.toRingHom p' q (dvd_refl _) _]; exact kc _ i

/--
---
conclusion: Lax641446.TowerFiber.norm
---
Multiplication by the image of a global element is the scalar
extension of its multiplication operator. Determinants commute with
scalar extension on a finite free module.
-/
theorem norm {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    [Module.Free R S] [Module.Finite R S] (x : S) :
    Algebra.norm T (1 ⊗ₜ[R] x : T ⊗[R] S)=algebraMap R T (Algebra.norm R x) := by
  have mult : LinearMap.mul T (T ⊗[R] S) (1 ⊗ₜ[R] x)=(LinearMap.mul R S x).baseChange T := by
    ext z; simp [Algebra.TensorProduct.tmul_mul_tmul]
  change ((LinearMap.mul T (T ⊗[R] S)) (1 ⊗ₜ[R] x)).det=algebraMap R T ((LinearMap.mul R S x).det)
  rw [mult,LinearMap.det_baseChange]

end
end Lax641446Proofs.TowerFiber
