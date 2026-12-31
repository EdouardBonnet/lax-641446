import Lax641446.TowerComputedPencil
import Lax641446Proofs.TowerEquationList
import Lax641446Proofs.RowNormalization
import Lax641446Proofs.TowerPoints
import Lax641446Proofs.RankWalk
import Mathlib.Tactic

namespace Lax641446Proofs.TowerComputedPencil
open Lax641446.TowerTupleList Lax641446.TowerEquationList Lax641446.RowNormalization
open Lax641446.PencilPresentation Lax641446.TowerComputedPencil Lax641446.RowElimination
variable {F : Type} [Field F] [DecidableEq F] {q : ℕ}
set_option backward.isDefEq.respectTransparency false

/--
---
conclusion: Lax641446.TowerComputedPencil.correct
---
At the first level of degree at least d, the solved and evaluated
list spans a large enough space for normalization to succeed. Its
systematic rows belong to the code, whose product bound controls
the pencil. Count the rational tuples to obtain the length.
-/
theorem correct [Fintype F] [CharP F 2] (e : Fin q ≃ F) (s : ℕ) (positive : 0<s)
    (size : Fintype.card F=(2^s)^2) (rate μ : ℝ) (room : 2^s+1<Fintype.card F-2^s)
    (budget : 2*((2^s:ℕ)+1:ℕ)≤rate*(Fintype.card F-2^s:ℕ))
    (spatial : rate+1/(Fintype.card F:ℝ)≤μ) (mask : 2/((Fintype.card Fˣ:ℝ)-2)≤μ)
    (d : ℕ) (hd : 0<d) :
    ∃ C : Pencil F d μ, C.rate=rate ∧ C.m=(Fintype.card F-2^s)*(2^s)^(level s d) ∧
      C.m<(Fintype.card F-2^s)*(2^s)*d ∧ Lax641446.RankWalk.Pencil C.u rate ∧
      ∃ h : C.m=sizeOfList e s d, ∀ j, C.u j=compute e s d (j.cast h) := by
  let r := 2^s
  let n := level s d
  let B := generators e s n
  have hr : 1<r := Nat.one_lt_pow positive.ne' (by decide)
  have reaches : d≤r^n := Nat.le_pow_clog hr d
  have short : r^n<r*d := by
    cases hn : n with
    | zero => rw [pow_zero]; exact hr.trans_le (Nat.le_mul_of_pos_right r hd)
    | succ h =>
      have previous : h<Nat.clog r d := by change h<n; omega
      rw [pow_succ,Nat.mul_comm r d]
      exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_of_lt_clog previous) (by omega)
  obtain ⟨nd,listed⟩ := Lax641446.TowerTupleList.listing e s n
  have count : sizeOfList e s d = (Fintype.card F-r)*r^n := by
    change (enumerate e s n).length = _
    rw [←List.toFinset_card_of_nodup nd,listed,Lax641446.TowerPoints.count F s positive size n]
  have many : 0<Fintype.card F-r := by change r+1<_ at room; omega
  have pos : 0<sizeOfList e s d := by rw [count]; exact Nat.mul_pos many (hd.trans_le reaches)
  obtain ⟨_,rank,norm⟩ := Lax641446.TowerEquationList.span_bound e s positive size n room rate budget
  obtain ⟨R,t,hs,mem,ident⟩ := Lax641446.RowNormalization.systematic B d (reaches.trans rank)
  have eq (j : Fin (sizeOfList e s d)) (i : Fin d) : compute e s d j i = R i j := by
    unfold compute
    rw [show select (generators e s (level s d)) d = some (R,t) from hs]
  have rows (i : Fin d) : (fun j => compute e s d j i) ∈ space B := by
    simp only [eq]
    exact mem i
  have standard (i : Fin d) : ∃ j, compute e s d j = Pi.single i 1 := by
    refine ⟨t i,?_⟩
    funext k
    rw [eq,ident,Pi.single_apply]
  have walk := Lax641446.RankWalk.evaluated (space B) (compute e s d) rows rate norm
  refine ⟨⟨_,⟨⟨0,pos⟩⟩,compute e s d,rate,space B,rows,standard,norm,spatial,by simpa only [Fintype.card_units] using mask⟩,
    rfl,count,?_,walk,rfl,fun _ => rfl⟩
  change sizeOfList e s d < (Fintype.card F-r)*r*d
  rw [count,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left short many

end Lax641446Proofs.TowerComputedPencil
