import Lax641446.TowerLattice
import Mathlib.Tactic

namespace Lax641446Proofs.TowerLattice
open Lax641446.TowerLattice PowerSeries
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K]

private def monomial (r : ℕ) (z : PowerSeries K) (j : ℕ) : PowerSeries K := X^(j%r) * z^(j/r)

private theorem valuation {r : ℕ} {z : PowerSeries K} (order : z.order=r) (j : ℕ) :
    (monomial r z j).order=j := by
  rw [monomial,order_mul,order_X_pow,order_pow,order,nsmul_eq_mul]
  exact_mod_cast (show j%r+j/r*r=j by rw [Nat.mul_comm (j/r),Nat.mod_add_div])

private def digits (r : ℕ) (a : ℕ → K) (i : Fin r) : PowerSeries K :=
  PowerSeries.mk fun m => a (i+r*m)

private theorem coordinates (r : ℕ) (positive : 0<r) : Function.Bijective (digits (K:=K) r) := by
  let code (u : Fin r → PowerSeries K) (n : ℕ) := (u ⟨n%r,Nat.mod_lt _ positive⟩).coeff (n/r)
  have back (a : ℕ → K) : code (digits r a)=a := by
    funext n; change (digits r a _).coeff (n/r)=a n
    rw [digits,coeff_mk,Nat.mod_add_div]
  have forth (u : Fin r → PowerSeries K) : digits r (code u)=u := by
    funext i; ext m; rw [digits,coeff_mk]; dsimp [code]
    simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt i.isLt]
  exact ⟨fun a b eq => (back a).symm.trans ((congrArg code eq).trans (back b)),fun u => ⟨code u,forth u⟩⟩

private theorem coeff_block {r : ℕ} (positive : 0<r) {z : PowerSeries K} (order : z.order=r)
    (a : ℕ → K) (i : Fin r) (n : ℕ) :
    PowerSeries.coeff n (X^(i:ℕ) * (digits r a i).subst z) =
      ∑ m : Fin (n+1), a (i+r*m) * PowerSeries.coeff n (X^(i:ℕ)*z^(m:ℕ)) := by
  have cond : z.constantCoeff=0 := order_ne_zero_iff_constCoeff_eq_zero.mp (by rw [order]; exact_mod_cast positive.ne')
  simp only [coeff_X_pow_mul']
  by_cases h : (i:ℕ)≤n
  · simp only [if_pos h,coeff_subst' (HasSubst.of_constantCoeff_zero cond),smul_eq_mul,digits,coeff_mk]
    rw [Fin.sum_univ_eq_sum_range (fun d => a (i+r*d) * (z^d).coeff (n-i))]
    apply finsum_eq_finsetSum_of_support_subset
    intro m hm; by_contra outside
    have lt : n<m := by simpa using outside
    have ord : (z^m).order=(m*r : ℕ) := by rw [order_pow,order,nsmul_eq_mul]; norm_cast
    have below : n-(i:ℕ)<m*r := lt_of_le_of_lt (Nat.sub_le ..) (lt_of_lt_of_le lt (Nat.le_mul_of_pos_right _ positive))
    have eq := (order_eq_nat.mp ord).2 _ below
    exact hm (by simp [eq])
  · simp [h]

private theorem coefficient {r : ℕ} (positive : 0<r) {z : PowerSeries K} (order : z.order=r)
    (a : ℕ → K) (n : ℕ) :
    (assemble z (digits r a)).coeff n = ∑ j ∈ Finset.range (n+1), a j * (monomial r z j).coeff n := by
  let f (j : ℕ) := a j * (monomial r z j).coeff n
  have unpack (i : Fin r) (m : Fin (n+1)) :
      a (i+r*m) * PowerSeries.coeff n (X^(i:ℕ)*z^(m:ℕ)) = f (i+r*m) := by
    simp [f,monomial,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt i.isLt]
  simp only [assemble,map_sum,coeff_block positive order,unpack]
  rw [Finset.sum_comm,← Fintype.sum_prod_type (fun p : Fin (n+1) × Fin r => f (p.2+r*p.1))]
  have en : (∑ p : Fin (n+1) × Fin r, f (p.2+r*p.1)) = ∑ j : Fin ((n+1)*r), f j :=
    Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)
  rw [en,Fin.sum_univ_eq_sum_range f]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.le_mul_of_pos_right _ positive))
  intro j hj hjn
  have below : n<j := by simpa using hjn
  exact mul_eq_zero_of_right _ ((order_eq_nat.mp (valuation order j)).2 _ below)

private def recover (b : ℕ → PowerSeries K) (F : PowerSeries K) (n : ℕ) : K :=
  (F.coeff n - ∑ j : Fin n, recover b F j * (b j).coeff n) / (b n).coeff n
termination_by n
decreasing_by exact Fin.isLt _

/--
---
conclusion: Lax641446.TowerLattice.basis
---
Index the monomials by j modulo r and j divided by r. Their orders are
exactly j, so the coefficient equations are triangular with nonzero
diagonal. Recursion solves every equation and forces uniqueness.
-/
theorem basis (r : ℕ) (positive : 0<r) (z : PowerSeries K) (order : z.order=r) :
    Function.Bijective (assemble (r:=r) z) := by
  let b := monomial r z
  have diagonal (n : ℕ) : (b n).coeff n≠0 := (order_eq_nat.mp (valuation order n)).1
  have entry (a : ℕ → K) (n : ℕ) : (assemble z (digits r a)).coeff n =
      (∑ j : Fin n, a j * (b j).coeff n) + a n*(b n).coeff n := by
    rw [coefficient positive order,Finset.sum_range_succ,Fin.sum_univ_eq_sum_range (fun j => a j*(b j).coeff n)]
  have unique (a : ℕ → K) (F : PowerSeries K) (same : assemble z (digits r a)=F) : a=recover b F := by
    funext n; induction n using Nat.strong_induction_on with
    | h n ih =>
      have eq := entry a n; rw [same] at eq
      rw [recover,eq_div_iff (diagonal n)]
      have prev : (∑ j : Fin n, a j*(b j).coeff n) = ∑ j : Fin n, recover b F j*(b j).coeff n :=
        Finset.sum_congr rfl (fun j _ => by rw [ih _ j.isLt])
      rw [prev] at eq; linear_combination -eq
  constructor
  · intro u v same
    obtain ⟨a,rfl⟩ := (coordinates (K:=K) r positive).surjective u
    obtain ⟨c,rfl⟩ := (coordinates (K:=K) r positive).surjective v
    exact congrArg (digits r) ((unique _ _ same).trans (unique c _ rfl).symm)
  · intro F; refine ⟨digits r (recover b F),?_⟩
    ext n; rw [entry,recover.eq_def b F n,div_mul_cancel₀ _ (diagonal n)]; ring

end
end Lax641446Proofs.TowerLattice
