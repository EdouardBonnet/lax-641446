import Lax641446.ScoreFreezing
import Mathlib.Tactic

namespace Lax641446Proofs.ScoreFreezing
open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.ScoreFreezing
open scoped Classical
noncomputable section

/--
---
conclusion: Lax641446.ScoreFreezing.count
---
Delete forbidden slots from the universe, then remove the prescribed
frozen slots from the half. The remaining free choices give a
binomial coefficient, divided by the number of possible halves.
-/
theorem count {h : ℕ} (on off : Finset (Fin (2*h))) (separate : Disjoint on off)
    (small : on.card ≤ h) : chance on off =
      (((2*h-off.card-on.card).choose (h-on.card) : ℕ):ℝ) / ((2*h).choose h:ℝ) := by
  let U : Finset (Fin (2*h)) := Finset.univ
  let K := U.powersetCard h
  have allowed : on ⊆ U \ off := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,Finset.disjoint_left.mp separate hi⟩
  have sets : K.filter (fits on off) = ((U \ off).powersetCard h).filter (on ⊆ ·) := by
    ext v
    simp only [K,Finset.mem_filter,Finset.mem_powersetCard,fits]
    constructor
    · rintro ⟨⟨hu,card⟩,inc,dis⟩
      exact ⟨⟨fun i hi => Finset.mem_sdiff.mpr ⟨hu hi,Finset.disjoint_right.mp dis hi⟩,card⟩,inc⟩
    · rintro ⟨⟨allow,card⟩,inc⟩
      exact ⟨⟨allow.trans Finset.sdiff_subset,card⟩,inc,
        Finset.disjoint_right.mpr (fun i hv => (Finset.mem_sdiff.mp (allow hv)).2)⟩
  have good : (K.filter (fits on off)).card = (2*h-off.card-on.card).choose (h-on.card) := by
    rw [sets,Finset.card_filter_powersetCard_subset on (U \ off) h allowed small,
      Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  let den := ((2*h).choose h:ℝ)
  change (∑ u : ↥K, 1/den*(if fits on off u.val then 1 else 0)) = _
  rw [← Finset.mul_sum,Finset.sum_coe_sort K (fun u => if fits on off u then (1:ℝ) else 0),
    ←Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one,good]
  ring

private theorem require_frozen {N K : ℕ} (hn : 0 < N) (hk : 0 < K) (enough : N ≤ 4*K) :
    N.choose K ≤ 4*(N-1).choose (K-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.succ_sub_one]
  apply Nat.le_of_mul_le_mul_left (c := k+1) _ (by omega)
  calc
    _ = (n+1)*n.choose k := by rw [Nat.add_one_mul_choose_eq]; exact Nat.mul_comm _ _
    _ ≤ 4*(k+1)*n.choose k := Nat.mul_le_mul_right _ enough
    _ = _ := by ring

private theorem require_live {N K : ℕ} (hk : K < N) (enough : N ≤ 4*(N-K)) :
    N.choose K ≤ 4*(N-1).choose K := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  simp only [Nat.succ_sub_one]
  apply Nat.le_of_mul_le_mul_left (c := n+1-K) _ (by omega)
  calc
    _ = n.choose K*(n+1) := by rw [Nat.choose_mul_succ_eq]; exact Nat.mul_comm _ _
    _ ≤ n.choose K*(4*(n+1-K)) := Nat.mul_le_mul_left _ enough
    _ = _ := by ring

private theorem ratio (h a b : ℕ) (small : 2*(a+b) ≤ h) :
    (2*h).choose h ≤ 4^(a+b)*(2*h-b-a).choose (h-a) := by
  induction a with
  | zero =>
    simp only [zero_add,Nat.sub_zero] at small ⊢
    induction b with
    | zero => simp
    | succ b ih =>
      have step := require_live (N := 2*h-b) (K := h) (by omega) (by omega)
      calc
        _ ≤ 4^b*(2*h-b).choose h := ih (by omega)
        _ ≤ 4^b*(4*(2*h-b-1).choose h) := Nat.mul_le_mul_left _ step
        _ = _ := by rw [pow_succ]; simp only [Nat.sub_sub]; ring
  | succ a ih =>
    have step := require_frozen (N := 2*h-b-a) (K := h-a) (by omega) (by omega) (by omega)
    calc
      _ ≤ 4^(a+b)*(2*h-b-a).choose (h-a) := ih (by omega)
      _ ≤ 4^(a+b)*(4*(2*h-b-a-1).choose (h-a-1)) := Nat.mul_le_mul_left _ step
      _ = _ := by rw [Nat.succ_add,pow_succ, Nat.sub_sub (2*h-b) a 1, Nat.sub_sub h a 1]; ring

/--
---
conclusion: Lax641446.ScoreFreezing.lower
---
Requiring one more slot to be frozen or live retains at least a
quarter of the previously allowed choices. The two binomial recurrences
multiply this bound over all prescriptions.
-/
theorem lower {h : ℕ} (on off : Finset (Fin (2*h))) (separate : Disjoint on off)
    (small : 2*(on.card+off.card) ≤ h) : (1/4:ℝ)^(on.card+off.card) ≤ chance on off := by
  rw [Lax641446.ScoreFreezing.count on off separate (by omega),div_pow,one_pow]
  have pos : 0 < ((2*h).choose h:ℝ) := by exact_mod_cast Nat.choose_pos (show h ≤ 2*h by omega)
  apply (div_le_div_iff₀ (by positivity) pos).mpr
  simp only [one_mul]
  have r := ratio h on.card off.card small
  rw [Nat.mul_comm (4^_) _] at r
  exact_mod_cast r

/--
---
conclusion: Lax641446.ScoreFreezing.capture
---
The stages sample independently even though the freezing bits within
one stage are dependent. The product of the per-stage lower bounds
has exponent equal to the total number of prescribed slots.
-/
theorem capture {M : ℕ} (h : Fin M → ℕ) (on off : (j : Fin M) → Finset (Fin (2*h j)))
    (separate : ∀ j, Disjoint (on j) (off j)) (small : ∀ j, 2*((on j).card+(off j).card) ≤ h j) :
    (1/4:ℝ)^(∑ j, ((on j).card+(off j).card)) ≤
      mean (freezeLaw h) (fun u => if ∀ j, fits (on j) (off j) (u j).val then 1 else 0) := by
  let g (j : Fin M) (a : Half (h j)) := if fits (on j) (off j) a.val then (1:ℝ) else 0
  have point (u : (j : Fin M) → Half (h j)) :
      (if ∀ j, fits (on j) (off j) (u j).val then (1:ℝ) else 0) = ∏ j, g j (u j) := by
    by_cases ok : ∀ j, fits (on j) (off j) (u j).val
    · simp [g,ok]
    · obtain ⟨i,miss⟩ := not_forall.mp ok
      rw [if_neg ok]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g,miss])).symm
  simp only [mean,freezeLaw,point,←Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j a => (half (h j)).weight a*g j a),←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => Lax641446.ScoreFreezing.lower (on i) (off i) (separate i) (small i))

end
end Lax641446Proofs.ScoreFreezing
