import Lax641446.TowerRamifiedRun
import Mathlib.Tactic

namespace Lax641446Proofs.TowerRamifiedRun
open Lax641446.TowerIntegral Lax641446.TowerInfinity Lax641446.TowerRamifiedRun Module
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K]

private theorem rhs_uniformizer (r : ℕ) (large : 1<r) :
    (rhs r ((incl K PowerSeries.X)⁻¹)).order= -1 := by
  let u : PowerSeries K := PowerSeries.X^r+PowerSeries.X
  have ord : u.order=1 := by
    apply (PowerSeries.order_eq_nat (n:=1)).mpr
    constructor
    · simp [u,PowerSeries.coeff_X_pow,show 1≠r by omega]
    · intro n hn; have e : n=0 := by omega
      simp [u,e,show r≠0 by omega]
  have order : (incl K u).order=1 := Lax641446.TowerNorm.regular u 1 ord
  have nz : incl K u≠0 := fun h => by simp [h] at order
  have total := HahnSeries.order_mul nz (inv_ne_zero nz)
  rw [mul_inv_cancel₀ nz,HahnSeries.order_one,order] at total
  simpa only [rhs,inv_inv,show (incl K PowerSeries.X)^r+incl K PowerSeries.X=incl K u by simp [u]] using (show ((incl K u)⁻¹).order= -1 by omega)

private def initial (r : ℕ) (x : LaurentSeries K) (first : (rhs r x).order= -1) : Run K r 0 x := by
  let b := Basis.singleton (Fin 0 → Fin r) (LaurentSeries K)
  have d : Algebra.discr (LaurentSeries K) b=1 := by
    have eq : Algebra.traceMatrix (LaurentSeries K) b=1 := by
      ext i j; rw [Subsingleton.elim i j]; simp [b,Algebra.traceMatrix_apply,Algebra.traceForm_apply]
    rw [Algebra.discr_def,eq,Matrix.det_one]
  refine {
    E := LaurentSeries K
    chart := RingEquiv.refl _
    y := fun _ => x
    initial := rfl
    steps := Fin.elim0
    next_pole := first
    basis := b
    monomials := fun _ => by simp [b,Basis.singleton_apply]
    regular := ?_
    norm := fun _ _ => by simp
    discr_ne := d ▸ one_ne_zero
    disc := by rw [d]; simp }
  intro t
  have coeff (i : Fin 0 → Fin r) : b.repr t i=t := by simp [b,Basis.singleton_repr]
  simp only [RingEquiv.refl_apply,coeff]
  exact ⟨fun h _ => h,fun h => h (fun i => i.elim0)⟩

set_option maxHeartbeats 600000 in
private theorem extend [CharP K 2] (s : ℕ) (positive : 0<s) {n : ℕ} {x : LaurentSeries K}
    (L : Run K (2^s) n x) : Nonempty (Run K (2^s) (n+1) x) := by
  let r := 2^s
  let F := LaurentSeries K
  have large : 1<r := one_lt_pow₀ (by decide) positive.ne'
  obtain ⟨D⟩ := Lax641446.TowerRamifiedModel.construct L.chart s positive (rhs r (L.y 0)) L.next_pole
  let j := algebraMap L.E D.T
  let _ := (j.comp (algebraMap F L.E)).toAlgebra
  have : IsScalarTower F L.E D.T := IsScalarTower.of_algebraMap_eq' rfl
  let y : Fin (n+2) → D.T := Fin.cons D.generator (fun i => j (L.y i))
  let h : Fin r × (Fin n → Fin r) ≃ (Fin (n+1) → Fin r) := Fin.consEquiv (fun _ : Fin (n+1) => Fin r)
  let B := (L.basis.smulTower' D.basis).reindex h
  have basis_val (u : Fin (n+1) → Fin r) : B u=L.basis (fun i => u i.succ) • D.basis (u 0) := by
    dsimp only [B]; rw [Basis.reindex_apply,Basis.smulTower'_apply]; rfl
  have coeff (t : D.T) (u : Fin (n+1) → Fin r) :
      B.repr t u=L.basis.repr (D.basis.repr t (u 0)) (fun i => u i.succ) := by
    dsimp only [B]; rw [Basis.repr_reindex_apply,Basis.smulTower'_repr]; rfl
  let d := Algebra.discr L.E D.basis
  have relorder : (L.chart d).order=2*((r:ℤ)-1) := D.disc
  have dnz : d≠0 := by
    intro h0
    rw [h0,map_zero,HahnSeries.order_zero] at relorder
    exact (by exact_mod_cast large : (1:ℤ)<r).not_ge (by omega)
  let : Module.Finite F L.E := Module.Finite.of_basis L.basis
  let : Module.Finite L.E D.T := Module.Finite.of_basis D.basis
  have nnz : Algebra.norm F d≠0 := Algebra.norm_ne_zero_iff.mpr dnz
  have disc : Algebra.discr F B=(Algebra.discr F L.basis)^r*Algebra.norm F d := by
    rw [show Algebra.discr F B=Algebra.discr F (L.basis.smulTower' D.basis) by dsimp only [B]; rw [Basis.coe_reindex,Algebra.discr_reindex]]
    simpa only [Fintype.card_fin] using Lax641446.TowerTrace.composition L.basis D.basis
  refine ⟨{
    E := D.T
    chart := D.chart
    y := y
    initial := ?_
    steps := ?_
    next_pole := ?_
    basis := B
    monomials := ?_
    regular := ?_
    norm := ?_
    discr_ne := disc ▸ mul_ne_zero (pow_ne_zero _ L.discr_ne) nnz
    disc := ?_ }⟩
  · rw [show y (Fin.last (n+1))=j (L.y (Fin.last n)) from Fin.cons_last ..,L.initial]; rfl
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · change D.generator^r+D.generator=rhs r (j (L.y 0))
      simpa only [j,rhs,map_inv₀,map_add,map_pow] using D.equation
    · rw [Fin.castSucc_succ]; simp only [y,Fin.cons_succ]
      simpa only [rhs,map_inv₀,map_add,map_pow] using congrArg j (L.steps k)
  · change (D.chart (rhs r D.generator)).order= -1
    have moved : D.chart (rhs r D.generator)=rhs r ((incl K PowerSeries.X)⁻¹) := by simp only [rhs,map_inv₀,map_add,map_pow,D.pole]
    exact moved ▸ rhs_uniformizer r large
  · intro u
    rw [basis_val,L.monomials,D.powers,Algebra.smul_def,Fin.prod_univ_succ]
    simp only [map_prod,map_pow,map_inv₀,Fin.castSucc_succ,y,Fin.cons_succ]
    change (∏ i : Fin n, (j (L.y i.castSucc))⁻¹^(u i.succ:ℕ))*D.generator⁻¹^(u 0:ℕ)=D.generator⁻¹^(u 0:ℕ)*_
    rw [mul_comm]
  · intro t
    rw [D.regular]; simp only [coeff]
    constructor
    · intro h u; exact (L.regular _).mp (h (u 0)) _
    · intro h i; exact (L.regular _).mpr (fun v => h (Fin.cons i v))
  · intro t nz
    rw [←Algebra.norm_norm (S:=L.E),L.norm _ (Algebra.norm_ne_zero_iff.mpr nz)]
    exact D.norm t nz
  · rw [disc,HahnSeries.order_mul (pow_ne_zero r L.discr_ne) nnz,HahnSeries.order_pow,
      L.disc,L.norm d dnz,relorder,nsmul_eq_mul,pow_succ]
    dsimp only [r]
    push_cast
    ring

/--
---
conclusion: Lax641446.TowerRamifiedRun.construct
---
Once the right side has a simple pole the next generator is the
inverse uniformizer. Its next right side again has a simple pole.
Compose the relative bases and the norms. At each step the new
discriminant order is r times the old order plus 2(r-1).
-/
theorem construct {K : Type} [Field K] [CharP K 2] (s : ℕ) (positive : 0<s) (n : ℕ)
    (x : LaurentSeries K) (first : (rhs (2^s) x).order= -1) : Nonempty (Run K (2^s) n x) := by
  induction n with
  | zero => exact ⟨initial _ _ first⟩
  | succ n ih => obtain ⟨L⟩ := ih; exact extend s positive L

end
end Lax641446Proofs.TowerRamifiedRun
