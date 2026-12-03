import Lax641446.LineSupport
import Mathlib.Tactic

namespace Lax641446Proofs.LineSupport

open Lax641446.LineSupport
open scoped Classical
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Fintype V] [Module K V]

omit [Fintype V] in
private theorem roots_on_line (f : V → K) {x h : V} (hx : f x ≠ 0)
    {p : Polynomial K} (line : ∀ a : K, p.eval a = f (x+a • h)) :
    (∑ a : Kˣ, if f (x+(a : K) • h) = 0 then (1 : ℝ) else 0) ≤ p.natDegree := by
  let Z := Finset.univ.filter (fun a : Kˣ => f (x+(a : K) • h) = 0)
  have hp : p ≠ 0 := by
    intro zero
    exact hx (by simpa [zero] using (line 0).symm)
  have roots : (Z.image (fun a : Kˣ => (a : K))).card ≤ p.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro a ha
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    apply (Polynomial.mem_roots hp).mpr
    simpa [Polynomial.IsRoot,line] using (Finset.mem_filter.mp hu).2
  rw [Finset.card_image_of_injective _ Units.val_injective] at roots
  rw [Finset.sum_boole]
  exact_mod_cast roots

private theorem scalar_average (w : V → ℝ) (g : V → ℝ)
    (scalar : ∀ (a : Kˣ) (h : V), w ((a : K) • h) = w h) :
    ∑ h, w h * ∑ a : Kˣ, g ((a : K) • h) = (Fintype.card Kˣ : ℝ) * ∑ h, w h * g h := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have one (a : Kˣ) : ∑ h : V, w h * g ((a : K) • h) = ∑ h, w h * g h := by
    calc
      _ = ∑ h : V, w ((a : K) • h) * g ((a : K) • h) :=
        Finset.sum_congr rfl (fun h _ => by rw [scalar])
      _ = _ := Equiv.sum_comp (MulAction.toPerm a) (fun h : V => w h * g h)
  simp [one,Finset.mul_sum]

/--
---
conclusion: Lax641446.LineSupport.return_at
---
At a fixed nonzero base the good directions contribute at most the degree
many roots each. Rescaling the step preserves its law.
-/
theorem return_at (f : V → K) (w : V → ℝ) (good : Finset V) (D : ℕ) (ρ : ℝ)
    (w_nonneg : ∀ h, 0 ≤ w h) (w_total : ∑ h, w h = 1)
    (scalar : ∀ (a : Kˣ) (h : V), w ((a : K) • h) = w h)
    (outside : ∑ h ∈ (Finset.univ \ good), w h ≤ ρ)
    (x : V) (hx : f x ≠ 0)
    (lines : ∀ h ∈ good, ∃ p : Polynomial K, p.natDegree ≤ D ∧
      ∀ a : K, p.eval a = f (x + a • h)) :
    1-ρ-(D : ℝ)/Fintype.card Kˣ ≤ stepMass w (support f) x := by
  let Q : ℝ := Fintype.card Kˣ
  let miss (h : V) : ℝ := if f (x+h) = 0 then 1 else 0
  have qpos : 0 < Q := by dsimp [Q]; positivity
  have bound (h : V) : ∑ a : Kˣ, miss ((a : K) • h) ≤ D + if h ∈ good then 0 else Q := by
    by_cases hg : h ∈ good
    · obtain ⟨p,hp,he⟩ := lines h hg
      simpa [hg,miss] using (roots_on_line f hx he).trans (show (p.natDegree : ℝ) ≤ D by exact_mod_cast hp)
    · have small : ∑ a : Kˣ, miss ((a : K) • h) ≤ ∑ _ : Kˣ, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        unfold miss
        split <;> norm_num
      simp [hg,Q] at small ⊢
      linarith
  have cost : ∑ h : V, w h * (if h ∈ good then 0 else Q) = (∑ h ∈ (Finset.univ \ good), w h) * Q := by
    have e : (Finset.univ \ good) = Finset.univ.filter (fun h => h ∉ good) := by ext; simp
    rw [e,Finset.sum_mul,Finset.sum_filter]
    exact Finset.sum_congr rfl fun h _ => by by_cases hh : h ∈ good <;> simp [hh]
  have hsum : Q * ∑ h, w h * miss h ≤ D + ρ*Q := by
    rw [← scalar_average w miss scalar]
    calc
      _ ≤ ∑ h, w h * ((D : ℝ) + if h ∈ good then 0 else Q) :=
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (bound h) (w_nonneg h)
      _ = D + (∑ h ∈ (Finset.univ \ good), w h)*Q := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib,← Finset.sum_mul,w_total,cost,one_mul]
      _ ≤ _ := by gcongr
  have total : stepMass w (support f) x + (∑ h, w h * miss h) = 1 := by
    rw [stepMass,← Finset.sum_add_distrib,← w_total]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hh : f (x+h) = 0 <;> simp [support,miss,hh]
  have hdiv : (∑ h, w h * miss h)-ρ ≤ D / Q := (le_div_iff₀ qpos).mpr (by linarith)
  change 1-ρ-(D : ℝ)/Q ≤ _
  linarith

/--
---
conclusion: Lax641446.LineSupport.gap
---
At a support point the line polynomial is nonzero. Among the nonzero scalars there are at
most $D$ roots in a good direction. Scalar invariance preserves the direction law. Average the
resulting return probability over support points and use the internal-edge estimate.
-/
theorem gap (f : V → K) (w : V → ℝ) (good : Finset V) (D : ℕ) (ρ ε : ℝ)
    (w_nonneg : ∀ h, 0 ≤ w h) (w_total : ∑ h, w h = 1)
    (scalar : ∀ (a : Kˣ) (h : V), w ((a : K) • h) = w h)
    (outside : ∑ h ∈ (Finset.univ \ good), w h ≤ ρ)
    (lines : ∀ x : V, ∀ h ∈ good, ∃ p : Polynomial K, p.natDegree ≤ D ∧
      ∀ a : K, p.eval a = f (x + a • h))
    (mix : InternalEdgeBound w ε) :
    f = 0 ∨ 1 - ρ - (D : ℝ) / Fintype.card Kˣ - ε ≤ density (support f) := by
  by_cases zero : f = 0
  · exact Or.inl zero
  right
  have s_pos : (support f).Nonempty := by
    by_contra! empty
    apply zero
    funext x
    by_contra hx
    have mem : x ∈ support f := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
    simp [empty] at mem
  have npos : (0 : ℝ) < (support f).card := by exact_mod_cast Finset.card_pos.mpr s_pos
  have lower : (support f).card * (1-ρ-(D : ℝ)/Fintype.card Kˣ) ≤
      ∑ x ∈ support f, stepMass w (support f) x := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun x hx => Lax641446.LineSupport.return_at f w good D ρ w_nonneg w_total scalar outside
      x (Finset.mem_filter.mp hx).2 (lines x)
  have h := (mul_le_mul_iff_right₀ npos).mp (lower.trans (mix _ s_pos))
  linarith

end Lax641446Proofs.LineSupport
