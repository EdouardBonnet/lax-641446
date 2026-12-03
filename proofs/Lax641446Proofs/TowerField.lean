import Lax641446.TowerField
import Mathlib.Tactic

namespace Lax641446Proofs.TowerField
open Lax641446.TowerField Lax641446.TowerInfinity Lax641446.TowerIntegral
open Polynomial
open scoped BigOperators Classical
noncomputable section

open scoped RatFunc in
private def origin (K : Type) [Field K] : RatFunc K →+* LaurentSeries K := algebraMap _ _

private def start (K : Type) [Field K] (r : ℕ) : Level K r 0 where
  F := RatFunc K
  x := fun _ => RatFunc.X⁻¹
  initial := rfl
  equations := Fin.elim0
  basis := Module.Basis.singleton _ _
  monomials := fun _ => by simp [Module.Basis.singleton_apply]
  trace_one := by
    intro _ _ _ _
    let b := Module.Basis.singleton (Fin 0 → Fin r) (RatFunc K)
    have eq : Algebra.traceMatrix (RatFunc K) b=1 := by
      ext i j; rw [Subsingleton.elim i j]; simp [b,Algebra.traceMatrix_apply,Algebra.traceForm_apply]
    rw [Algebra.discr_def,show Algebra.traceMatrix (RatFunc K) _=1 from eq,Matrix.det_one]
  embed := origin K
  pole := by
    rw [map_inv₀]; congr 1
    exact (RatFunc.coe_X (F:=K)).trans (PowerSeries.coe_X (R:=K)).symm

set_option maxHeartbeats 800000 in
private def extend {K : Type} [Field K] {r n : ℕ} (large : 1<r) (L : Level K r n) : Level K r (n+1) := by
  let p := nextPolynomial r (L.x 0)
  obtain ⟨irr,size,toField⟩ := Lax641446.TowerInfinity.step r large (L.x 0) L.embed L.pole
  have : Fact (Irreducible p) := ⟨irr⟩
  let pb := AdjoinRoot.powerBasis irr.ne_zero
  let j := AdjoinRoot.of p
  let w := AdjoinRoot.root p
  let xs : Fin (n+2) → AdjoinRoot p := Fin.cons w (fun i => j (L.x i))
  let e : Fin r × (Fin n → Fin r) ≃ (Fin (n+1) → Fin r) := Fin.consEquiv (fun _ : Fin (n+1) => Fin r)
  let rel : Module.Basis (Fin r) L.F (AdjoinRoot p) := pb.basis.reindex (finCongr size)
  let out := (L.basis.smulTower' rel).reindex e
  refine {
    F := AdjoinRoot p
    x := xs
    initial := ?_
    equations := ?_
    basis := out
    monomials := ?_
    trace_one := ?_
    embed := toField.choose
    pole := ?_ }
  · rw [show xs (Fin.last (n+1))=j (L.x (Fin.last n)) from Fin.cons_last ..,L.initial]; rfl
  · intro i; refine Fin.cases ?_ (fun k => ?_) i
    · have eq := AdjoinRoot.eval₂_root p
      rw [show p= X^r+X-C (rhs r (L.x 0)) by rfl,eval₂_sub,eval₂_add,eval₂_pow,eval₂_X,eval₂_C] at eq
      change w^r + w - j (rhs r (L.x 0))=0 at eq
      change w^r + w = rhs r (j (L.x 0))
      simpa only [rhs,map_inv₀,map_add,map_pow] using sub_eq_zero.mp eq
    · rw [Fin.castSucc_succ]; simp only [xs,Fin.cons_succ]
      simpa only [rhs,map_inv₀,map_add,map_pow] using congrArg j (L.equations k)
  · intro u
    rw [show out u=L.basis (fun i => u i.succ) • rel (u 0) by dsimp only [out]; rw [Module.Basis.reindex_apply,Module.Basis.smulTower'_apply]; rfl]
    rw [L.monomials,show rel (u 0)=w^(u 0:ℕ) by dsimp only [rel]; rw [Module.Basis.reindex_apply,pb.basis_eq_pow]; rfl,Algebra.smul_def]
    rw [Fin.prod_univ_succ]
    simp only [map_prod,map_pow,Fin.castSucc_succ,xs,Fin.cons_succ]
    change (∏ i : Fin n,j (L.x i.castSucc)^(u i.succ:ℕ)) * w^(u 0:ℕ) = w^(u 0:ℕ) * _
    rw [mul_comm]
  · intro _ s positive er; subst r
    let inclK := (algebraMap (RatFunc K) L.F).comp (algebraMap K (RatFunc K))
    have : CharP L.F 2 := charP_of_injective_ringHom inclK.injective 2
    have relative : Algebra.discr L.F pb.basis=1 := Lax641446.TowerTrace.additive s positive (rhs (2^s) (L.x 0)) irr
    have base := L.trace_one s positive rfl
    have top : Algebra.discr (RatFunc K) out=Algebra.discr (RatFunc K) (L.basis.smulTower' rel) := by
      dsimp only [out]; rw [Module.Basis.coe_reindex,Algebra.discr_reindex]
    have mid : Algebra.discr L.F rel=Algebra.discr L.F pb.basis := by
      dsimp only [rel]; rw [Module.Basis.coe_reindex,Algebra.discr_reindex]
    change Algebra.discr (RatFunc K) out=1
    refine top.trans ((Lax641446.TowerTrace.composition (R:=RatFunc K) (S:=L.F) (T:=AdjoinRoot p) L.basis rel).trans ?_)
    rw [base,one_pow,one_mul,mid,relative,map_one]
  · exact toField.choose_spec

private theorem level_degree {K : Type} [Field K] {r n : ℕ} (L : Level K r n) :
    Module.finrank (RatFunc K) L.F=r^n := by
  simpa using Module.finrank_eq_card_basis L.basis

/--
---
conclusion: Lax641446.TowerField.construct
---
At every step the embedding at infinity proves irreducibility over the
current field. Adjoining its additive root gives the next power basis.
Multiplying this basis by the existing monomial basis gives the basis of
the full tower, indexed by r choices per exponent.
-/
theorem construct (K : Type) [Field K] (r : ℕ) (large : 1<r) (n : ℕ) :
    ∃ L : Level K r n, Module.finrank (RatFunc K) L.F = r^n := by
  let chain : ∀ n : ℕ, Level K r n := Nat.rec (start K r) (fun _ L => extend large L)
  exact ⟨chain n,level_degree (chain n)⟩

end
end Lax641446Proofs.TowerField
