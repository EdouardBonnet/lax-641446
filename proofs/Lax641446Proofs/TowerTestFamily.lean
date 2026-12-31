import Lax641446.TowerTestFamily
import Mathlib.Tactic

namespace Lax641446Proofs.TowerTestFamily
open Lax641446.PencilPresentation Lax641446.PrimitiveFamily Lax641446.QuadraticLines Lax641446.GapReduction
open Lax641446.BlockLayout Lax641446.RankWalk Lax641446.MatrixQuestions Lax641446.FormulaAddresses
open Lax641446.TowerTestFamily Lax641446.MaskedParity
open scoped Classical
noncomputable section

/--
---
conclusion: Lax641446.TowerTestFamily.positions
---
The m outer products span a space of dimension at most m. Take one
copy for each ordered pair of blocks and one multiplicative mask.
-/
theorem positions {K : Type} [Field K] [Fintype K] {d : ℕ} {μ : ℝ} (C : Pencil K d μ) :
    bits C≤(Fintype.card K)^(101^2*C.m+1) := by
  let q := Fintype.card K
  have rk : Module.finrank K (span C.u)≤C.m := by
    exact (finrank_range_le_card (R:=K) (M:=Mat K d) (fun j : Fin C.m => outer (C.u j))).trans_eq (Fintype.card_fin _)
  have block : Fintype.card (span C.u)≤q^C.m := by
    rw [Module.card_eq_pow_finrank (K:=K)]
    exact Nat.pow_le_pow_right (Fintype.card_pos) rk
  have masks : Fintype.card Kˣ≤q := by rw [Fintype.card_units]; exact Nat.sub_le _ _
  change Fintype.card ((Groups → Groups → span C.u) × Kˣ)≤_
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Lax641446.BlockLayout.positions]
  calc
    _ ≤ ((q^C.m)^101)^101*q := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left block _) _) masks
    _ = q^(101^2*C.m+1) := by rw [←pow_mul,←pow_mul,←pow_succ]; congr 1; ring

private theorem field_parameters (μ : ℝ) (pos : 0<μ) :
    ∃ s : ℕ, 0<s ∧ 16≤2^s ∧ (8:ℝ)≤μ*(2:ℝ)^s := by
  obtain ⟨a,ha⟩ := exists_nat_gt (8/μ)
  let s := max a 16
  have high : s<2^s := Nat.lt_two_pow_self
  have v : a≤s := le_max_left _ _
  have w : 16≤s := le_max_right _ _
  refine ⟨s,lt_of_lt_of_le (by decide : 0<16) w,w.trans high.le,?_⟩
  have ha' := (div_lt_iff₀ pos).mp ha
  have lift : (a:ℝ)≤(2:ℝ)^s := by exact_mod_cast v.trans high.le
  exact (by simpa [mul_comm] using ha'.le : (8:ℝ)≤μ*a).trans (mul_le_mul_of_nonneg_left lift pos.le)

theorem inputs (μ : ℝ) (pos : 0<μ) :
    ∃ s : ℕ, 0<s ∧
      let K := Ground s
      let : Fintype K := Fintype.ofFinite K
      let r := 2^s
      let q := Fintype.card K
      ∃ rate : ℝ, q=r^2 ∧ r+1<q-r ∧ 2*((r:ℕ)+1:ℕ)≤rate*(q-r:ℕ) ∧
        rate+1/(q:ℝ)≤μ ∧ 2/((Fintype.card Kˣ:ℝ)-2)≤μ ∧ 128≤Fintype.card Kˣ ∧
        Nonempty (Times K) ∧ ∃ bit : K →+ ZMod 2, ∃ a, bit a≠0 := by
  obtain ⟨s,hs,big,large⟩ := field_parameters μ pos
  let K := Ground s
  let : Fintype K := Fintype.ofFinite K
  let r := 2^s
  let q := Fintype.card K
  let rate : ℝ := 4/r
  have size : q=r^2 := by
    rw [show q=Nat.card (GaloisField 2 (2*s)) from Nat.card_eq_fintype_card.symm,
      GaloisField.card 2 (2*s) (by omega),Nat.mul_comm, pow_mul]
  have rbig : (16:ℝ)≤r := by exact_mod_cast big
  have rp : 0<(r:ℝ) := by linarith
  have rq : r≤q := by rw [size]; nlinarith [show 16≤r from big]
  have qeq : (q:ℝ)=(r:ℝ)^2 := by exact_mod_cast size
  have qreal : (r:ℝ)≤q := by exact_mod_cast rq
  have mass : (8:ℝ)≤μ*r := by simpa [r] using large
  have room : r+1<q-r := by
    have : r+r+1<q := by rw [size]; nlinarith [show 16≤r from big]
    omega
  have budget : 2*((r:ℕ)+1:ℕ)≤rate*(q-r:ℕ) := by
    rw [Nat.cast_sub rq]
    dsimp only [rate]; rw [div_mul_eq_mul_div,le_div_iff₀ rp]
    push_cast; nlinarith
  have spatial : rate+1/(q:ℝ)≤μ := by
    have inv : 1/(q:ℝ)≤1/(r:ℝ) := one_div_le_one_div_of_le rp qreal
    calc
      _ ≤ 4/(r:ℝ)+1/r := add_le_add_right inv _
      _ = 5/(r:ℝ) := by ring
      _ ≤ μ := (div_le_iff₀ rp).mpr (by linarith)
  have units : Fintype.card Kˣ=q-1 := Fintype.card_units K
  have qlarge : 129≤q := by rw [size]; nlinarith [show 16≤r from big]
  have mask : 2/((Fintype.card Kˣ:ℝ)-2)≤μ := by
    rw [units,Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
    have cmp : (r:ℝ)≤(q:ℝ)-1-2 := by nlinarith
    exact (div_le_iff₀ (rp.trans_le cmp)).mpr (by nlinarith [mul_le_mul_of_nonneg_left cmp pos.le])
  have times : Nonempty (Times K) := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact (show 4≤q by omega))
  obtain ⟨bit,nb⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) (one_ne_zero (α:=K))
  exact ⟨s,hs,rate,size,room,budget,spatial,mask,by rw [units]; omega,times,bit.toAddMonoidHom,1,nb⟩

/--
---
conclusion: Lax641446.TowerTestFamily.sampled_family
---
Fix a power of two r large enough for the requested mixing, and use
the field of order r squared for every formula. A nonzero linear
functional to its binary prime field supplies the mask bit. Use the
least tower level reaching the formula address width and apply the
formula tests to its pencil. The address-width bound turns the count
of masked matrix positions into a common polynomial size bound.
-/
theorem sampled_family (mix : ℝ) (positive : 0<mix) :
    ∃ (μ B : ℝ) (extras power : ℕ), 0<μ ∧ μ≤mix ∧ ∀ F : Formula,
      ∃ (b : ℕ) (D : BitSystem b), Lax641446.FiniteSeedLaws.Input D ∧ b≤(2*(3*formulaSize F+1))^power ∧
        D.mixing=μ ∧ D.B=B ∧ D.extras=extras ∧ (∀ j, (D.ordinary j).arity=22) ∧
        (Satisfiable F → ∃ f : D.questions.space → D.questions.K,
          (∀ x h, 0<D.questions.directions.weight h → Line f x h) ∧
          ∀ j e, (D.ordinary j).check e (fun i => f ((D.ordinary j).query e i))) ∧
        (¬Satisfiable F → FieldGap D Lax641446.FormulaTests.tolerance) := by
  let μ := min mix (1/10^6)
  have pos : 0<μ := lt_min positive (by norm_num)
  obtain ⟨s,hs,h⟩ := inputs μ pos
  let K := Ground s
  let : Fintype K := Fintype.ofFinite K
  let r := 2^s
  let q := Fintype.card K
  let c := (q-r)*r
  obtain ⟨rate,size,room,budget,spatial,mask,large,times,bit,nb⟩ := h
  change q=r^2 at size
  let power := 2*s*(101^2*c+1)
  refine ⟨μ,(Fintype.card Kˣ:ℝ),Fintype.card (Kind K),power,pos,min_le_left _ _,fun F => ?_⟩
  have ⟨hd,small⟩ := Lax641446.FormulaAddresses.size F
  obtain ⟨C,_,_,short,_⟩ := Lax641446.TowerPencil.construct K s hs size rate μ room budget spatial mask (width F) hd
  obtain ⟨D,seeded,props⟩ := Lax641446.FormulaTests.with_seeds F μ (min_le_right _ _) large times bit nb C
  refine ⟨bits C,D,seeded,?_,props⟩
  have qpow : q=2^(2*s) := by rw [size,Nat.mul_comm,pow_mul]
  calc
    bits C ≤ q^(101^2*C.m+1) := Lax641446.TowerTestFamily.positions C
    _ ≤ q^((101^2*c+1)*width F) := by
      apply Nat.pow_le_pow_right Fintype.card_pos
      nlinarith [show C.m≤c*width F from short.le]
    _ = (2^width F)^power := by rw [qpow,←pow_mul,←pow_mul]; congr 1; dsimp [power]; ring
    _ ≤ _ := Nat.pow_le_pow_left small _

/--
---
conclusion: Lax641446.TowerTestFamily.family
---
The formula family over the common tower field gives the stated bounds
on bit positions and the common rejection gap.
-/
theorem family (mix : ℝ) (positive : 0<mix) :
    ∃ (μ B : ℝ) (extras power : ℕ), 0<μ ∧ μ≤mix ∧ ∀ F : Formula,
      ∃ (b : ℕ) (D : BitSystem b), b≤(2*(3*formulaSize F+1))^power ∧
        D.mixing=μ ∧ D.B=B ∧ D.extras=extras ∧ (∀ j, (D.ordinary j).arity=22) ∧
        (Satisfiable F → ∃ f : D.questions.space → D.questions.K,
          (∀ x h, 0<D.questions.directions.weight h → Line f x h) ∧
          ∀ j e, (D.ordinary j).check e (fun i => f ((D.ordinary j).query e i))) ∧
        (¬Satisfiable F → FieldGap D Lax641446.FormulaTests.tolerance) := by
  obtain ⟨μ,B,k,n,hμ,hm,all⟩ := Lax641446.TowerTestFamily.sampled_family mix positive
  refine ⟨μ,B,k,n,hμ,hm,fun F => ?_⟩
  obtain ⟨b,D,_,rest⟩ := all F
  exact ⟨b,D,rest⟩

end
end Lax641446Proofs.TowerTestFamily
