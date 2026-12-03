import Lax641446.MatrixDecoding
import Lax641446Proofs.ClauseInterpolation
import Lax641446Proofs.BlockLayout
import Mathlib.Tactic

namespace Lax641446Proofs.MatrixDecoding
open Lax641446.MatrixVerifier Lax641446.ClauseOracle Lax641446.ClauseInterpolation Lax641446.TagFields
open Lax641446.OraclePacking Lax641446.RankWalk Lax641446.BlockLayout Lax641446.GapReduction Lax641446.ClauseGates
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K] {d m : ℕ} (u : Fin m → Vec K d)
variable (std : ∀ i, ∃ j, u j=Pi.single i 1) (k : Fin d)

private def input (ss : Fin 3 → Finset (Fin d)) : G u
  | .inl (.inl i),.inl (.inl j) => if i=j then diagBlock u std (fun a => if a∈ss i then 1 else 0) else 0
  | _,_ => 0

private def joinSlots (ss : Fin 3 → Finset (Fin d)) : Finset (Triple (Fin d)) :=
  Finset.univ.filter (fun p => p.2∈ss p.1)

private lemma slotsJoin (ss : Fin 3 → Finset (Fin d)) : slots (joinSlots ss)=ss := by
  funext i; ext j; simp [slots,joinSlots]

private lemma flatInput (ss : Fin 3 → Finset (Fin d)) :
    flatten u (addressData u (input u std ss)) = Lax641446.MinorSlack.diagonal (joinSlots ss) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases e : i=j <;> by_cases t : a=b <;> simp_all [flatten,addressData,input,addr,Lax641446Proofs.BlockLayout.diagBlock_val,diag,
    Lax641446.MinorSlack.diagonal,Matrix.diagonal,joinSlots]

private lemma flatInj : Function.Injective (flatten u) := by
  intro A B eq; funext i j; apply Subtype.ext; funext a b
  exact congrFun (congrFun eq (i,a)) (j,b)

private lemma inputSlack (ss : Fin 3 → Finset (Fin d)) (P : G u → K) (e : Equation) :
    slackValue u std k P e (input u std ss)=0 := by
  let T := addressData u (input u std ss)
  obtain ⟨v,_,z⟩ := Lax641446.BlockLayout.shifts u std T
  have flat : flatten u T=Lax641446.MinorSlack.diagonal (joinSlots ss) := flatInput u std ss
  have offZero : offBlocks u std T=0 := by
    apply flatInj u; rw [v,flat]; ext i j
    by_cases h : i=j <;> simp [off,Lax641446.MinorSlack.diagonal,Matrix.diagonal,h,flatten]
  have boolZero : diagonalBlocks u std (fun x => x^2-x) T=0 := by
    apply flatInj u; rw [z,flat]; ext i j
    by_cases h : i=j
    · subst j; by_cases q : i∈joinSlots ss <;> simp [diagonalBool,Lax641446.MinorSlack.diagonal,Matrix.diagonal,q,flatten]
    · simp [diagonalBool,h,flatten]
  have putZero : put u false 0=0 := by
    funext i j
    rcases i with (i|⟨a,i⟩)|i <;> rcases j with (j|⟨b,j⟩)|j <;> simp [put]
  have stepZero (f : G u → K) (A : G u) : step u f false 0 A=0 := by simp [step,putZero]
  change step u _ false (offBlocks u std T) _ + step u _ false (offBlocks u std T) _ +
    step u _ false (diagonalBlocks u std (fun x => x^2-x) T) _ = 0
  rw [offZero,boolZero]; simp only [stepZero,add_zero]

/--
---
conclusion: Lax641446.MatrixDecoding.decode
---
Test each triple of Boolean addresses on its actual block-diagonal
matrix. Any two matrices with equal first blocks have equal assignment
selector differences by invariance. At these triples all three slack
contributions vanish. Applying the resulting gate identities gives the
assignment on the original literal indices.
-/
theorem decode (F : Formula) (address : ℕ → Finset (Fin d))
    (P : G u → K) (identities : ∀ e A, mainValue u std k F address P e A=slackValue u std k P e A)
    (invariance : ∀ (A V : G u), V (addr 0) (addr 0)=0 →
      fetch u std k P .assignment (A+V)=fetch u std k P .assignment A) : Satisfiable F := by
  let X (s : Finset (Fin d)) := fetch u std k P .assignment (input u std (fun _ => s))
  let Y (ss : Fin 3 → Finset (Fin d)) (a : Pattern) := fetch u std k P (.gate false a) (input u std ss)
  let Z (ss : Fin 3 → Finset (Fin d)) (a : Pattern) := fetch u std k P (.gate true a) (input u std ss)
  have same (A B : G u) (h : B (addr 0) (addr 0)=A (addr 0) (addr 0)) :
      fetch u std k P .assignment B=fetch u std k P .assignment A := by
    have hv : (B-A) (addr 0) (addr 0)=0 := sub_eq_zero.mpr h
    have eq := invariance A (B-A) hv
    rwa [add_sub_cancel] at eq
  have xi (ss : Fin 3 → Finset (Fin d)) (i : Fin 3) :
      fetch u std k P .assignment (permute u i (input u std ss))=X (ss i) := by
    apply same
    have swap : swapLabel i (addr 0)=addr i := by simp [swapLabel,addr]
    change input u std ss (swapLabel i (addr 0)) (swapLabel i (addr 0)) = _
    rw [swap]; simp [input,addr]
  have pub (ss : Fin 3 → Finset (Fin d)) (a : Pattern) :
      publicTable (K:=K) F address a (flatten u (addressData u (input u std ss)))=publicValue F address ss a := by
    rw [flatInput,publicTable,(Lax641446Proofs.ClauseInterpolation.extension _).2,slotsJoin]
  have zero (ss : Fin 3 → Finset (Fin d)) (e : Equation) : mainValue u std k F address P e (input u std ss)=0 :=
    (identities e _).trans (inputSlack u std k ss P e)
  have clauses : Identities F address X Y Z := by
    constructor
    · intro s
      simpa only [mainValue,xi,←sq] using zero (fun _ => s) .boolean
    · intro ss a
      refine ⟨?_,?_,?_⟩
      · simpa only [mainValue,xi,pub,sub_eq_zero,Y] using zero ss (.first a)
      · simpa only [mainValue,xi,sub_eq_zero,Z] using zero ss (.second a)
      · exact zero ss (.exclusion a)
  exact ⟨_,Lax641446.ClauseGates.sound F address X Y Z clauses⟩

end
end Lax641446Proofs.MatrixDecoding
