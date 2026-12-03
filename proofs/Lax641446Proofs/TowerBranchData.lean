import Lax641446.TowerBranchData
import Mathlib.Tactic

namespace Lax641446Proofs.TowerBranchData
open Lax641446.TowerIntegral Lax641446.TowerInfinity Lax641446.TowerZeroBranches Lax641446.TowerBranchData Module
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K]

private def trivial (r : ℕ) (x : LaurentSeries K) : Data K r 0 x := by
  let F := LaurentSeries K
  let b := Basis.singleton Unit F
  have d : Algebra.discr F b=1 := by
    have gram : Algebra.traceMatrix F b=1 := by ext i j; rw [Subsingleton.elim i j]; simp [b,Algebra.traceMatrix_apply,Algebra.traceForm_apply]
    rw [Algebra.discr_def,gram,Matrix.det_one]
  refine {
    I := Unit
    J := fun _ => Unit
    E := fun _ => F
    chart := fun _ => RingEquiv.refl _
    y := fun _ _ => x
    initial := fun _ => rfl
    steps := fun _ => Fin.elim0
    basis := fun _ => b
    monomials := fun _ _ => ⟨fun i => i.elim0,by simp [b,Basis.singleton_apply]⟩
    separate := fun i j h => (h (Subsingleton.elim i j)).elim
    regular := ?_
    norm := fun _ _ _ => by rw [Algebra.norm_self]; rfl
    discr_ne := fun _ => d ▸ one_ne_zero
    disc := fun _ => by rw [d]; simp
    degree := by simp }
  intro i t
  have coeff (j : Unit) : b.repr t j=t := by simp [b,Basis.singleton_repr]
  simp only [RingEquiv.refl_apply,coeff]
  exact ⟨fun h _ => h,fun h => h ()⟩

private def one {r n : ℕ} {x : LaurentSeries K} (D : Lax641446.TowerRamifiedRun.Run K r n x) : Data K r n x where
  I := Unit
  J := fun _ => Fin n → Fin r
  E := fun _ => D.E
  chart := fun _ => D.chart
  y := fun _ => D.y
  initial := fun _ => D.initial
  steps := fun _ => D.steps
  basis := fun _ => D.basis
  monomials := fun _ u => ⟨fun i => (u i:ℕ),D.monomials u⟩
  separate := fun i j h => (h (Subsingleton.elim i j)).elim
  regular := fun _ => D.regular
  norm := fun _ => D.norm
  discr_ne := fun _ => D.discr_ne
  disc := fun _ => by simpa using D.disc
  degree := by simp

set_option maxHeartbeats 600000 in
private def join {r n : ℕ} {x : LaurentSeries K} (z : Fin r ↪ LaurentSeries K)
    (eq : ∀ i, (z i)^r+z i=rhs r x) (D : ∀ i, Data K r n (z i)) : Data K r (n+1) x := by
  let F := LaurentSeries K
  let P := Σ i, (D i).I
  let Y (a : P) : Fin (n+2) → (D a.1).E a.2 := Fin.snoc ((D a.1).y a.2) (algebraMap F _ x)
  let ordP : LinearOrder P := LinearOrder.lift' (Fintype.equivFin P) (Fintype.equivFin P).injective
  refine {
    I := P
    finiteI := inferInstance
    orderI := ordP
    J := fun p => (D p.1).J p.2
    finiteJ := fun p => (D p.1).finiteJ p.2
    decJ := fun p => (D p.1).decJ p.2
    E := fun p => (D p.1).E p.2
    field := fun p => (D p.1).field p.2
    base := fun p => (D p.1).base p.2
    chart := fun p => (D p.1).chart p.2
    y := Y
    initial := fun p => Fin.snoc_last ..
    steps := ?_
    basis := fun p => (D p.1).basis p.2
    monomials := ?_
    separate := ?_
    regular := fun p => (D p.1).regular p.2
    norm := fun p => (D p.1).norm p.2
    discr_ne := fun p => (D p.1).discr_ne p.2
    disc := fun p => (D p.1).disc p.2
    degree := ?_ }
  · intro p i
    refine Fin.lastCases ?_ (fun l => ?_) i
    · simp only [Y,Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last,(D p.1).initial]
      simpa only [rhs,map_inv₀,map_pow,map_add] using congrArg (algebraMap F ((D p.1).E p.2)) (eq p.1)
    · rw [←Fin.castSucc_succ]; simp only [Y,Fin.snoc_castSucc]; exact (D p.1).steps p.2 l
  · intro p j
    obtain ⟨v,hv⟩ := (D p.1).monomials p.2 j
    refine ⟨Fin.snoc v 0,?_⟩
    rw [Fin.prod_univ_castSucc]; simpa only [Fin.snoc_castSucc,Fin.snoc_last,pow_zero,mul_one,Y] using hv
  · rintro ⟨i,u⟩ ⟨j,v⟩ h
    by_cases hi : i=j
    · subst j
      have hu : u≠v := fun e => h (by rw [e])
      obtain ⟨l,a,b,hab,hua,hvb⟩ := (D i).separate u v hu
      exact ⟨l.castSucc,a,b,hab,(Fin.snoc_castSucc ..).trans hua,(Fin.snoc_castSucc ..).trans hvb⟩
    · refine ⟨(Fin.last n).castSucc,z i,z j,fun e => hi (z.injective e),?_,?_⟩
      · exact (Fin.snoc_castSucc ..).trans ((D i).initial u)
      · exact (Fin.snoc_castSucc ..).trans ((D j).initial v)
  · change (∑ p : Σ i, (D i).I, Fintype.card ((D p.1).J p.2))=r^(n+1)
    rw [Fintype.sum_sigma]
    simp [(fun i => (D i).degree),pow_succ,Nat.mul_comm]

/--
---
conclusion: Lax641446.TowerBranchData.construct
---
A stopped branch has degree 1. A ramified suffix uses its Laurent
field and reciprocal monomial basis. At a split, append the common
previous variable to every child tuple and take all their leaves.
Children of different roots differ in a base-field coordinate,
and the degrees sum to r times the degree of one subtree.
-/
theorem construct {K : Type} [Field K] [CharP K 2] (s : ℕ) (positive : 0<s) {n : ℕ} {x : LaurentSeries K}
    (tree : Branches K (2^s) n x) : Nonempty (Data K (2^s) n x) := by
  induction tree with
  | stop x => exact ⟨trivial _ x⟩
  | ramify n x h => exact (Lax641446.TowerRamifiedRun.construct s positive n x h).map one
  | split z eq _ ih => exact ⟨join z eq (fun i => (ih i).some)⟩

end
end Lax641446Proofs.TowerBranchData
