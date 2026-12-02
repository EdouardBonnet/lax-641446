import Lax641446.RationalTables

namespace Lax641446Proofs.RationalTables

open Lax641446.FiniteWeights Lax641446.RationalTables
noncomputable section
variable {k : ℕ}

private theorem cast_push {s m : ℕ} (π : Fin s → ℚ) (x : Fin s → Fin m → ℚ)
    (key : Fin s → Fin m → Fin k) (i : Fin k) :
    ((push π x key i : ℚ) : ℝ) = push (fun u => (π u : ℝ)) (fun u j => (x u j : ℝ)) key i := by
  unfold push
  push_cast
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : key u j = i <;> simp [h]

private theorem total_push {s m : ℕ} (π : Fin s → ℝ) (x : Fin s → Fin m → ℝ)
    (key : Fin s → Fin m → Fin k) :
    total (push π x key) = ∑ u, π u * ∑ j, x u j := by
  unfold total push
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp

private theorem push_mono (X : Experiment k) {x y : Fin X.seeds → Fin X.slots → ℝ}
    (h : ∀ u j, x u j ≤ y u j) (i : Fin k) :
    push (fun u => (X.seed u : ℝ)) x X.key i ≤ push (fun u => (X.seed u : ℝ)) y X.key i := by
  apply Finset.sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _ (show (0:ℝ) ≤ X.seed u by exact_mod_cast X.seed_nonneg u)
  apply Finset.sum_le_sum
  intro j _
  split <;> first | exact h u j | exact le_rfl

private theorem entries (d : ℕ) (hd : 0 < d) (x : ℝ) (hx : 0 ≤ x) :
    (floorEntry d x : ℝ) ≤ x ∧ x ≤ (ceilEntry d x : ℝ) ∧
    x - (floorEntry d x : ℝ) ≤ 1 / (d : ℝ) ∧ (ceilEntry d x : ℝ) - x ≤ 1 / (d : ℝ) := by
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  have pos := mul_nonneg dp.le hx
  have fl := Nat.floor_le pos
  have ce := Nat.le_ceil ((d : ℝ)*x)
  have ff := Nat.lt_floor_add_one ((d : ℝ)*x)
  have cc := Nat.ceil_lt_add_one pos
  unfold floorEntry ceilEntry
  push_cast
  constructor
  · exact (div_le_iff₀ dp).mpr (by linarith)
  refine ⟨(le_div_iff₀ dp).mpr (by linarith),?_,?_⟩ <;>
    field_simp <;> try rw [mul_comm x (d : ℝ)]
  all_goals linarith

private theorem total_error (X : Experiment k) (precision : ℕ) (hp : 0 < precision)
    (x y : Fin X.seeds → Fin X.slots → ℝ)
    (entry : ∀ s j, x s j - y s j ≤ 1 / (X.denominator precision : ℝ)) :
    total (push (fun u => (X.seed u : ℝ)) x X.key) -
      total (push (fun u => (X.seed u : ℝ)) y X.key) ≤ 1 / (precision : ℝ) := by
  let d := X.denominator precision
  have hp' : (0 : ℝ) < precision := by exact_mod_cast hp
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.mul_pos hp (Nat.succ_pos X.slots)
  have factor : (X.slots : ℝ) / d ≤ 1 / (precision : ℝ) := by
    apply (div_le_div_iff₀ hd hp').mpr
    dsimp [d,Experiment.denominator]
    push_cast
    nlinarith
  have row (s) : (∑ j, (x s j - y s j)) ≤ (X.slots : ℝ) / d := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => entry s j
    simpa [d,div_eq_mul_inv] using h
  rw [total_push,total_push,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ s, (X.seed s : ℝ) * ((X.slots : ℝ) / d) := by
      apply Finset.sum_le_sum
      intro s _
      rw [← mul_sub,← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left (row s) (by exact_mod_cast X.seed_nonneg s)
    _ = (X.slots : ℝ) / d := by
      rw [← Finset.sum_mul,← Rat.cast_sum,X.seed_total,Rat.cast_one,one_mul]
    _ ≤ _ := factor

/--
---
conclusion: Lax641446.RationalTables.bounds
---
Each local rounding error is at most one grid step. Summing over local outcomes and averaging over the probability law on seeds gives the total error on the keys.
-/
theorem bounds (X : Experiment k) (precision : ℕ) (hp : 0 < precision) :
    (∀ i, 0 ≤ X.lower precision i ∧ (X.lower precision i : ℝ) ≤ X.law i ∧
      X.law i ≤ (X.upper precision i : ℝ)) ∧
    total X.law - total (fun i => (X.lower precision i : ℝ)) ≤ 1 / (precision : ℝ) ∧
    total (fun i => (X.upper precision i : ℝ)) - total X.law ≤ 1 / (precision : ℝ) := by
  have hd : 0 < X.denominator precision := Nat.mul_pos hp (Nat.succ_pos _)
  have each (s j) := entries _ hd (X.entry (X.pattern s) j) (X.entry_nonneg _ _)
  unfold Experiment.lower Experiment.upper Experiment.law
  simp_rw [cast_push]
  refine ⟨fun i => ⟨?_,push_mono X (fun s j => (each s j).1) i,
    push_mono X (fun s j => (each s j).2.1) i⟩,
    total_error X precision hp _ _ (fun s j => (each s j).2.2.1),
    total_error X precision hp _ _ (fun s j => (each s j).2.2.2)⟩
  apply Finset.sum_nonneg
  intro s _
  apply mul_nonneg (X.seed_nonneg s)
  apply Finset.sum_nonneg
  intro j _
  split <;> first | exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) | exact le_rfl

private theorem positive_term {n : ℕ} (f : Fin n → ℚ) (h : 0 < ∑ i, f i) :
    ∃ i, 0 < f i := by
  by_contra! all
  exact h.not_ge (Finset.sum_nonpos fun i _ => all i)

/--
---
conclusion: Lax641446.RationalTables.positive_lower
---
Any positive retained key includes one positive seed times at least one grid step.
-/
theorem positive_lower (X : Experiment k) (precision : ℕ) (hp : 0 < precision)
    (δ : ℚ) (hδ : ∀ s, 0 < X.seed s → δ ≤ X.seed s) (i : Fin k)
    (hi : 0 < X.lower precision i) :
    δ / X.denominator precision ≤ X.lower precision i := by
  let d := X.denominator precision
  have hd : (0 : ℚ) < d := by exact_mod_cast Nat.mul_pos hp (Nat.succ_pos X.slots)
  let f (s : Fin X.seeds) (j : Fin X.slots) :=
    if X.key s j = i then floorEntry d (X.entry (X.pattern s) j) else 0
  have hf (s j) : 0 ≤ f s j := by
    unfold f floorEntry
    split <;> positivity
  have hs (s) : 0 ≤ X.seed s * ∑ j, f s j :=
    mul_nonneg (X.seed_nonneg _) (Finset.sum_nonneg fun j _ => hf s j)
  change 0 < ∑ s, X.seed s * ∑ j, f s j at hi
  obtain ⟨s,pos⟩ := positive_term _ hi
  have sp : 0 < X.seed s := pos_of_mul_pos_left pos (Finset.sum_nonneg fun j _ => hf s j)
  have rowpos := pos_of_mul_pos_right pos sp.le
  obtain ⟨j,jp⟩ := positive_term _ rowpos
  have step : 1 / (d : ℚ) ≤ f s j := by
    dsimp only [f] at jp ⊢
    split at jp <;> rename_i hx
    · rw [if_pos hx]
      unfold floorEntry at jp ⊢
      have npos : 0 < ⌊(d : ℝ) * X.entry (X.pattern s) j⌋₊ := by
        by_contra! hn
        simp [Nat.eq_zero_of_le_zero hn] at jp
      exact div_le_div_of_nonneg_right (by exact_mod_cast npos) hd.le
    · exact (lt_irrefl _ jp).elim
  change δ / (d : ℚ) ≤ ∑ s, X.seed s * ∑ j, f s j
  calc
    _ ≤ X.seed s / d := div_le_div_of_nonneg_right (hδ s sp) hd.le
    _ = X.seed s * (1 / d) := by ring
    _ ≤ X.seed s * ∑ j, f s j := mul_le_mul_of_nonneg_left
      (step.trans (Finset.single_le_sum (fun j _ => hf s j) (Finset.mem_univ j))) sp.le
    _ ≤ _ := Finset.single_le_sum (fun s _ => hs s) (Finset.mem_univ s)

end
end Lax641446Proofs.RationalTables
