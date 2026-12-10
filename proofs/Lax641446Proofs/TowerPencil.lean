import Lax641446.TowerPencil
import Mathlib.Tactic

namespace Lax641446Proofs.TowerPencil
open Lax641446.TowerField Lax641446.TowerGroundSpace Lax641446.TowerZeroCount
open Lax641446.PencilPresentation
open scoped Classical
noncomputable section
variable (F : Type) [Field F] [Fintype F] [CharP F 2]

/--
---
conclusion: Lax641446.TowerPencil.construct
---
Choose the least level with degree at least d. Its descended section
space and its code have the same dimension, at least the tower degree.
Normalize independent columns and count every rational position.
-/
theorem construct (s : ℕ) (positive : 0<s) (size : Fintype.card F=(2^s)^2)
    (rate μ : ℝ) (room : 2^s+1<Fintype.card F-2^s)
    (budget : 2*((2^s:ℕ)+1:ℕ)≤rate*(Fintype.card F-2^s:ℕ))
    (spatial : rate+1/(Fintype.card F:ℝ)≤μ) (mask : 2/((Fintype.card Fˣ:ℝ)-2)≤μ)
    (d : ℕ) (hd : 0<d) :
    ∃ C : Pencil F d μ, C.rate=rate ∧ C.m=(Fintype.card F-2^s)*(2^s)^(Nat.clog (2^s) d) ∧
      C.m<(Fintype.card F-2^s)*(2^s)*d ∧ Lax641446.RankWalk.Pencil C.u rate := by
  let r := 2^s
  let n := Nat.clog r d
  let k := AlgebraicClosure F
  have hr : 1<r := Nat.one_lt_pow positive.ne' (by decide)
  have reaches : d≤r^n := Nat.le_pow_clog hr d
  have short : r^n<r*d := by
    cases hn : n with
    | zero => rw [pow_zero]; exact hr.trans_le (Nat.le_mul_of_pos_right r hd)
    | succ h =>
      have previous : h<Nat.clog r d := by change h<n; omega
      rw [pow_succ,Nat.mul_comm r d]
      exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_of_lt_clog previous) (by omega)
  obtain ⟨L,evalL,_⟩ := Lax641446.TowerField.evaluable k r hr n
  obtain ⟨D⟩ := Lax641446.TowerZeroCount.construct (F:=F) s positive size n L evalL
  obtain ⟨H,large⟩ := Lax641446.TowerGroundSpace.dimension F s positive size n L evalL
  obtain ⟨W,rank,domain⟩ := large H (le_refl H)
  obtain ⟨code,same,norm,_⟩ := Lax641446.TowerEvaluationCode.build s positive size n L evalL D H W domain room rate budget
  obtain ⟨u,rows,standard,quadratic⟩ := Lax641446.RankWalk.columns code d
    (reaches.trans (rank.trans same.ge)) rate norm
  have count : Fintype.card (Positions F s n)=(Fintype.card F-r)*r^n := by
    change Fintype.card (Lax641446.TowerRationalFiber.Bases F s × (Fin n → Fin r))=_
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      (Lax641446.TowerPoints.split F s positive size).1]
  have many : 0<Fintype.card F-r := by change r+1<_ at room; omega
  have pos : 0<Fintype.card (Positions F s n) := by rw [count]; exact Nat.mul_pos many (pow_pos (by omega) _)
  refine ⟨⟨_,⟨⟨0,pos⟩⟩,u,rate,code,rows,standard,norm,spatial,mask⟩,rfl,count,?_,quadratic⟩
  change Fintype.card (Positions F s n)<(Fintype.card F-r)*r*d
  rw [count,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left short many

end
end Lax641446Proofs.TowerPencil
