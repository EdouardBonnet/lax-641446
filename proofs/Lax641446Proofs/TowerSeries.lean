import Lax641446.TowerSeries
import Mathlib.Tactic

namespace Lax641446Proofs.TowerSeries
open Lax641446.TowerSeries
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K] [CharP K 2]

theorem coeff_pow (s n : ℕ) (f : PowerSeries K) :
    (f^(2^s)).coeff n = if (2^s)∣n then (f.coeff (n/(2^s)))^(2^s) else 0 := by
  have eq : PowerSeries.map (iterateFrobenius K 2 s) (PowerSeries.expand (2^s) (by positivity) f) = f^(2^s) :=
    MvPowerSeries.map_iterateFrobenius_expand 2 (by decide) f s
  rw [← eq,PowerSeries.coeff_map,PowerSeries.coeff_expand]
  split <;> first | rfl | exact map_zero _

/--
---
conclusion: Lax641446.TowerSeries.solution
---
Frobenius sends a coefficient at degree k to degree rk. At positive degree
n the equation recovers the coefficient from b at n and the previously
computed coefficient at n/r when r divides n. At degree zero it is the
chosen residue equation.
-/
theorem solution (s : ℕ) (positive : 0<s) (b : PowerSeries K) (β : K) (constant : β^(2^s)+β=b.coeff 0) :
    ∃! y : PowerSeries K, y.coeff 0=β ∧ y^(2^s)+y=b := by
  let r := 2^s
  have large : 1<r := one_lt_pow₀ (by decide) positive.ne'
  let z := lift r large b β
  have coeff (n : ℕ) : z.coeff n = term r large b β n := PowerSeries.coeff_mk ..
  have residue : z.coeff 0=β := by rw [coeff,term]; simp
  refine ⟨z,⟨residue,?_⟩,?_⟩
  · ext n; rw [map_add,coeff_pow]
    by_cases zero : n=0
    · subst n; simpa [residue] using constant
    · change (if r∣n then (z.coeff (n/r))^r else 0) + z.coeff n = _
      rw [coeff n,term,dif_neg zero]
      rw [← coeff (n/r)]
      linear_combination CharTwo.add_self_eq_zero (if r∣n then (z.coeff (n/r))^r else 0)
  · intro u hu; ext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases zero : n=0
      · subst n; exact hu.1.trans residue.symm
      have law := congrArg (PowerSeries.coeff n) hu.2
      rw [map_add,coeff_pow] at law
      change (if r∣n then (u.coeff (n/r))^r else 0) + u.coeff n = _ at law
      rw [ih (n/r) (Nat.div_lt_self (Nat.pos_of_ne_zero zero) large)] at law
      rw [coeff n,term,dif_neg zero,← coeff (n/r)]
      linear_combination law - CharTwo.add_self_eq_zero (if r∣n then (z.coeff (n/r))^r else 0)

/--
---
conclusion: Lax641446.TowerSeries.split
---
The residue polynomial has derivative 1 and splits over the algebraically
closed constants. Its r distinct roots lift separately, and the constant
coefficient of any power-series solution recovers its unique residue.
-/
theorem split [IsAlgClosed K] (s : ℕ) (positive : 0<s) (b : PowerSeries K) :
    ∃ y : Fin (2^s) ↪ PowerSeries K, ∀ z : PowerSeries K, z^(2^s)+z=b ↔ z∈Set.range y := by
  let r := 2^s
  have large : 1<r := one_lt_pow₀ (by decide) positive.ne'
  let p : Polynomial K := Polynomial.X^r + (Polynomial.X-Polynomial.C (b.coeff 0))
  have low : (Polynomial.X-Polynomial.C (b.coeff 0)).natDegree ≤ 1 := (Polynomial.natDegree_sub_le ..).trans (by simp)
  have degree : p.natDegree=r := by
    unfold p; rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using low.trans_lt large),Polynomial.natDegree_X_pow]
  have nz : p≠0 := by intro eq; simp [eq] at degree; omega
  have cast : (r:K)=0 := by simp [r,CharTwo.two_eq_zero,positive.ne']
  have sep : p.Separable := by
    simp [p,Polynomial.separable_def,Polynomial.derivative_X_pow,cast]; exact isCoprime_one_right
  let roots := p.roots.toFinset
  have card : roots.card = r := by
    rw [← degree, (IsAlgClosed.splits p).natDegree_eq_card_roots]
    exact Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots sep)
  have root (a : K) : a∈roots ↔ a^r+a=b.coeff 0 := by
    rw [Multiset.mem_toFinset,Polynomial.mem_roots nz]
    simp only [Polynomial.IsRoot,p,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_sub,Polynomial.eval_C]
    constructor <;> intro h <;> linear_combination h
  let ix : Fin r ≃ roots := (Fintype.equivFinOfCardEq ((Fintype.card_coe roots).trans card)).symm
  have sol (i : Fin r) := Lax641446.TowerSeries.solution s positive b (ix i) ((root _).mp (ix i).property)
  let y (i : Fin r) := (sol i).exists.choose
  have spec (i : Fin r) : (y i).coeff 0=(ix i:K) ∧ (y i)^r+y i=b := (sol i).exists.choose_spec
  have inj : Function.Injective y := fun i j eq => ix.injective (Subtype.ext ((spec i).1.symm.trans
    ((congrArg (PowerSeries.coeff 0) eq).trans (spec j).1)))
  refine ⟨⟨y,inj⟩,fun z => ⟨fun hz => ?_,?_⟩⟩
  · have c := congrArg (PowerSeries.coeff 0) hz
    rw [map_add,coeff_pow] at c
    have ok : z.coeff 0∈roots := (root _).mpr (by simpa [r] using c)
    let i := ix.symm ⟨_,ok⟩
    have eq : (ix i:K)=z.coeff 0 := by simp [i]
    exact ⟨i,(sol i).unique (spec i) ⟨eq.symm,hz⟩⟩
  · rintro ⟨i,rfl⟩; exact (spec i).2

end
end Lax641446Proofs.TowerSeries
