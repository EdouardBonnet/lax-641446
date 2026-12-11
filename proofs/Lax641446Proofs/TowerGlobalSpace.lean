import Lax641446.TowerFiniteWindow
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

/--
---
conclusion: Lax641446.TowerGlobalSpace.dimension
---
Use the explicit denominator window, which includes the allowed shift
at infinity, as the threshold in the dimension theorem.
-/
theorem dimension [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) :
    let r := 2^s
    let N := r^n
    let A := fixed K r
    ∃ H₀ : ℕ, ∀ H≥H₀, ∃ W : Submodule K (Numerators N A H), N≤Module.finrank K W ∧
      ∀ P, P∈W ↔ allowed L (r+1) (fieldValue L A H P) := by
  exact ⟨Lax641446.TowerAlgorithmBounds.window (2^s) n ((2^s)^n),
    Lax641446.TowerFiniteWindow.dimension s positive n L liftable⟩

end
end Lax641446Proofs.TowerGlobalSpace
