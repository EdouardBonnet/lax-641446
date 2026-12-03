import Lax641446.TowerGlobalSpace
import Mathlib.Tactic

namespace Lax641446Proofs.TowerGlobalSpace
open Module Polynomial Lax641446.TowerLocalBasis Lax641446.TowerField Lax641446.TowerJets
open Lax641446.TowerIntegral Lax641446.TowerCodimension Lax641446.TowerAmbient Lax641446.TowerGlobalSpace
open scoped Classical BigOperators TensorProduct
noncomputable section
variable {K : Type} [Field K]

/--
---
conclusion: Lax641446.TowerGlobalSpace.fixed_points
---
The fixed values are the roots of X to the r minus X. Its degree is r
and its derivative is minus one, so all its roots in the algebraically
closed constants are distinct.
-/
theorem fixed_points [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) :
    (fixed K (2^s)).card=2^s ∧ ∀ a : K, a∈fixed K (2^s) ↔ a^(2^s)=a := by
  let r := 2^s
  let p : Polynomial K := X^r-X
  have large : 1<r := one_lt_pow₀ (by decide) positive.ne'
  have degree : p.natDegree=r := by
    dsimp only [p]; rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using large),natDegree_X_pow]
  have nz : p≠0 := by intro h; simp [h] at degree; omega
  have cast : (r:K)=0 := by simp [r,CharTwo.two_eq_zero,positive.ne']
  have sep : p.Separable := by
    simp [p,Polynomial.separable_def,Polynomial.derivative_X_pow,cast]
    exact isCoprime_one_right.neg_right
  constructor
  · change p.roots.toFinset.card=r
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots sep),IsAlgClosed.card_roots_eq_natDegree,degree]
  · intro a
    change a∈p.roots.toFinset ↔ _
    rw [Multiset.mem_toFinset,Polynomial.mem_roots nz]
    simp [Polynomial.IsRoot,p,sub_eq_zero,r]

private theorem local_data [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) (u : Option K)
    (bad : ∀ a, u=some a → a^(2^s)=a) :
    let N := (2^s)^n
    ∃ δ≤N, ∃ h₀ : ℕ, ∀ h≥h₀, ∃ f : LatticeMap K N, Function.Injective f ∧ f.det.order.toNat=N*h+δ ∧
      ∀ (A : Finset K) (H d : ℕ) (P : Numerators N A H) (w : Fin N → PowerSeries K),
        (∀ i,incl K (w i)=(incl K PowerSeries.X)^(h+d)*place K u (coordinates N A H P i)) →
        (w∈LinearMap.range f ↔ regularAt L u d (fieldValue L A H P)) := by
  let N := (2^s)^n
  let := (place K u).toAlgebra
  let b := (L.basis.baseChange (LaurentSeries K)).reindex (numbering (2^s) n)
  obtain ⟨c,δ,integral,bound,nz,order⟩ := Lax641446.TowerLocalBasis.exceptional s positive n L liftable u bad
  obtain ⟨h₀,scaled⟩ := Lax641446.TowerScaledBasis.construct N δ b c integral nz order
  refine ⟨δ,bound,h₀,fun h hh => ?_⟩
  obtain ⟨f,inj,ord,test⟩ := scaled _ hh
  refine ⟨f,inj,ord,fun A H d P w hw => test (localValue L u d (fieldValue L A H P)) w (fun i => ?_)⟩
  rw [hw,pow_add,mul_assoc]
  congr 1
  exact (Lax641446.TowerJets.coefficients L A H P u d i).symm

/--
---
conclusion: Lax641446.TowerGlobalSpace.dimension
---
Take the maximum of the denominator-clearance exponents over the finite
exceptional set and infinity, allowing the extra shift at infinity.
The simultaneous local kernel has the claimed dimension by rank-nullity.
Its membership test is precisely integrality at those places, while
the common-denominator expressions are already integral everywhere else.
-/
theorem dimension [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) :
    let r := 2^s
    let N := r^n
    let A := fixed K r
    ∃ H₀ : ℕ, ∀ H≥H₀, ∃ W : Submodule K (Numerators N A H), N≤Module.finrank K W ∧
      ∀ P, P∈W ↔ allowed L (r+1) (fieldValue L A H P) := by
  let r := 2^s
  let N := r^n
  let D := r+1
  let A := fixed K r
  have ⟨card,atFixed⟩ := Lax641446.TowerGlobalSpace.fixed_points (K:=K) s positive
  let enum : Fin r ≃ A := (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans card)).symm
  let u : Fin (r+1) → Option K := Fin.lastCases none (fun j => some (enum j:K))
  have valid (i : Fin (r+1)) : ∀ a, u i=some a → a∈A := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [u]
    · intro a h; have eq : (enum j:K)=a := Option.some.inj (by simpa only [u,Fin.lastCases_castSucc] using h)
      exact eq ▸ (enum j).property
  have data (i : Fin (r+1)) := local_data s positive n L liftable (u i) (fun a h => (atFixed a).mp (valid i a h))
  choose δ bound h₀ scaled using data
  let M := Finset.univ.sup h₀
  refine ⟨M+D,fun H room => ?_⟩
  let h (i : Fin (r+1)) := if i=Fin.last r then H-D else H
  let d (i : Fin (r+1)) := if i=Fin.last r then D else 0
  have clear (i) : h₀ i≤h i := by
    have le : h₀ i≤M := Finset.le_sup (f:=h₀) (Finset.mem_univ i)
    dsimp only [h]; split <;> omega
  have plus (i) : h i+d i=H := by dsimp only [h,d]; split <;> omega
  choose f inj ord criterion using fun i => scaled i (h i) (clear i)
  choose j jets using fun i => Lax641446.TowerJets.jets N A H (u i) (valid i)
  have membership (P : Numerators N A H) :
      P∈permitted f j ↔ ∀ i,regularAt L (u i) (d i) (fieldValue L A H P) := by
    simp only [permitted,Submodule.mem_iInf,Submodule.mem_comap,Submodule.restrictScalars_mem]
    apply forall_congr'
    intro i
    exact criterion i A H (d i) P (j i P) (by rw [plus]; exact jets i P)
  have amb : Module.finrank K (Numerators N A H)=N*(1+(r+1)*H) := by
    rw [Module.finrank_pi_fintype]
    simp [(degreeLTEquiv K ((A.card+1)*H+1)).finrank_eq,show A.card=r from card,Nat.add_comm 1]
  refine ⟨permitted f j,Lax641446.TowerCodimension.dimension N r H (by omega) amb f inj j δ bound ord,?_⟩
  intro P
  rw [membership]
  constructor
  · intro ok
    constructor
    · intro a
      by_cases ha : a∈A
      · obtain ⟨i,hi⟩ := enum.surjective ⟨a,ha⟩
        have eq : (enum i:K)=a := congrArg Subtype.val hi
        simpa [u,d,Fin.castSucc_ne_last,eq] using ok i.castSucc
      · have outside : a^r+a≠0 := by intro eq; apply ha; apply (atFixed a).mpr; exact (add_eq_zero_iff_eq_neg.mp eq).trans (CharTwo.neg_eq a)
        exact Lax641446.TowerJets.ordinary s positive n L liftable A H P a outside ha
    · simpa [u,d,D] using ok (Fin.last r)
  · rintro ⟨hf,hi⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [u,d,D] using hi
    · simpa [u,d,Fin.castSucc_ne_last] using hf (enum j)

end
end Lax641446Proofs.TowerGlobalSpace
